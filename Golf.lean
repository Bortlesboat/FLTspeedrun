/- Offline search helper (never part of a submission).

Loads one Lean file, remembers the elaborator state before every command, and then answers
requests, one JSON object per line on stdin:

  {"op":"cmds"}                                   one line per command (range, time, constants)
  {"op":"tree","i":k}                             syntax tree of command k with byte ranges
  {"op":"base","i":k,"text":t}                    make t the text that later tries of k start from
  {"op":"try","id":n,"i":k,"text":t,"hb":h}       does t declare the same constants, no errors?
  {"op":"seg","id":n,"i":a,"j":b,"text":t,"hb":h} the same for the commands a..b (inclusive)
  {"op":"quit"}

Tries run in parallel; the answer lines carry the id. -/
import Lean
open Lean Elab

namespace Golf

/-- The head `.name` of a term, if it has one; `true` if a projection stands behind it. -/
partial def dotHead (s : Syntax) (lv : Bool := false) : Option Bool :=
  let k := s.getKind
  if k == ``Parser.Term.app || k == ``Parser.Term.explicitUniv then dotHead s[0] lv
  else if k == ``Parser.Term.proj || k == ``Parser.Term.pipeProj then dotHead s[0] true
  else if k == ``Parser.Term.explicit then dotHead s[1] lv
  else if k == ``Parser.Term.dotIdent then some lv
  else none

/-- `.name` without a known type fails at once.  Lean itself would first look up all constants with that name and
write a suggestion for each of them, which can take minutes and cannot be stopped. -/
def quickDot : Term.TermElab := fun stx ety? => do
  match dotHead stx with
  | none => throwUnsupportedSyntax
  | some true => throwError "no type for this name"
  | some false =>
    match ety? with
    | none => Term.tryPostpone; throwError "no type for this name"
    | some t =>
      if (← instantiateMVars t).consumeMData.getAppFn.isMVar then
        Term.tryPostpone; throwError "no type for this name"
      throwUnsupportedSyntax

structure Cmd where
  start : String.Pos.Raw
  stop : String.Pos.Raw
  before : Command.State
  after : Command.State
  stx : Syntax
  ms : Nat
  hb : Nat
  errs : Array String
  consts : Array ConstantInfo
  proofs : NameSet
  internals : Nat

structure Base where
  text : String
  ictx : Parser.InputContext
  snap : Language.Lean.CommandParsedSnapshot

def baseOpts : Options :=
  let o : Options := {}
  let o := o.setBool `autoImplicit false
  let o := o.setBool `Elab.async false
  let o := o.setBool `internal.cmdlineSnapshots false
  let o := o.setBool `linter.all false
  o

def errorsOf (log : MessageLog) (max := 3) (allowSorry := false) (quiet := false) : IO (Array String) := do
  let mut out := #[]
  for m in log.toList do
    if m.severity == .error || (!allowSorry && m.kind == `hasSorry) then
      if out.size < max then
        let txt ← if quiet then pure "" else pure ((← m.data.toString).take 400).toString
        out := out.push s!"{m.pos.line}:{m.pos.column} {txt}"
      else return out
  return out

def newConsts (b a : Environment) : Array ConstantInfo × Nat := Id.run do
  let bm := b.constants.map₂
  let mut out := #[]
  let mut k := 0
  for (n, ci) in a.constants.map₂.toList do
    unless bm.contains n do
      if n.isInternalDetail || n.hasMacroScopes then k := k + 1
      else out := out.push ci
  return (out, k)

/-- Names among `cs` whose type is a proposition (so that the value does not matter). -/
def proofNames (env : Environment) (cs : Array ConstantInfo) : IO NameSet := do
  let mut s : NameSet := {}
  for c in cs do
    if c.isTheorem then s := s.insert c.name else
    if c.isDefinition || c matches .opaqueInfo _ then
      let act : MetaM Bool := Meta.isProp c.type
      let r ← (act.run' {} {}).toIO { fileName := "", fileMap := default } { env } |>.toBaseIO
      if let .ok (true, _) := r then s := s.insert c.name
  return s

/-- The value with every proof in it replaced by a constant. -/
def eraseProofs (env : Environment) (e : Expr) : IO (Option Expr) := do
  let act : MetaM Expr := do
    Meta.transform e (pre := fun e => do
      if e.isLambda || e.isSort || e.isFVar || e.isBVar then return .continue
      if ← (try Meta.isProof e catch _ => pure false) then return .done (mkConst `aProof) else return .continue)
  let r ← (act.run' {} {}).toIO { fileName := "", fileMap := default, maxHeartbeats := 20000000 } { env } |>.toBaseIO
  return match r with
    | .ok (e, _) => some e
    | .error _ => none

def sameValue (e1 e2 : Environment) (x y : Expr) : IO Bool := do
  if x == y then return true
  match ← eraseProofs e1 x, ← eraseProofs e2 y with
  | some a, some b => return a == b
  | _, _ => return false

/-- `==` on types does not look at the brackets and the names of the arguments. -/
partial def sameArgs : Expr → Expr → Bool
  | .mdata _ a, b => sameArgs a b
  | a, .mdata _ b => sameArgs a b
  | .forallE n _ a i, .forallE m _ b j =>
    i == j && (n.eraseMacroScopes == m.eraseMacroScopes || n.hasMacroScopes && m.hasMacroScopes || i == .instImplicit) && sameArgs a b
  | _, _ => true

/-- the same brackets at every `∀` inside, which `==` does not look at -/
partial def sameBi (a b : Expr) : StateM (Std.HashSet Expr) Bool := do
  match a, b with
  | .mdata _ a, b => sameBi a b
  | a, .mdata _ b => sameBi a b
  | .bvar .., _ | .const .., _ | .sort .., _ | .lit .., _ | .fvar .., _ | .mvar .., _ => return true
  | a, b =>
    if (← get).contains a then return true
    modify (·.insert a)
    match a, b with
    | .forallE _ t u i, .forallE _ t' u' j => pure (i == j) <&&> sameBi t t' <&&> sameBi u u'
    | .lam _ t u _, .lam _ t' u' _ => sameBi t t' <&&> sameBi u u'
    | .app f x, .app g y => sameBi f g <&&> sameBi x y
    | .letE _ t v u _, .letE _ t' v' u' _ => sameBi t t' <&&> sameBi v v' <&&> sameBi u u'
    | .proj _ _ x, .proj _ _ y => sameBi x y
    | _, _ => return true

def sameConst (c d : ConstantInfo) (isProof : Bool) : Bool := Id.run do
  if c.levelParams.length != d.levelParams.length then return false
  let ls := c.levelParams.map mkLevelParam
  if !(d.type.instantiateLevelParams d.levelParams ls == c.type) then return false
  unless sameArgs c.type d.type && ((sameBi c.type d.type).run' {}).run do return false
  if isProof then return true
  match c, d with
  | .defnInfo x, .defnInfo y => return y.value.instantiateLevelParams y.levelParams ls == x.value && ((sameBi x.value y.value).run' {}).run
  | .thmInfo _, .thmInfo _ => return true
  | .inductInfo x, .inductInfo y => return x.ctors == y.ctors && x.numParams == y.numParams
  | .ctorInfo _, .ctorInfo _ => return true
  | .recInfo _, .recInfo _ => return true
  | .opaqueInfo x, .opaqueInfo y => return y.value.instantiateLevelParams y.levelParams ls == x.value
  | _, _ => return false

def withHeartbeats (st : Command.State) (hb : Nat) : Command.State :=
  match st.scopes with
  | s :: ss =>
    let opts := if hb == 0 then s.opts else s.opts.set `maxHeartbeats hb
    { st with scopes := { s with opts } :: ss, messages := {} }
  | [] => st

/-- Runs all of `text` from the state `st`; the first snapshot, the final state and the messages. -/
partial def runText (st : Command.State) (text : String) (old? : Option Base) (onStart : BaseIO Unit → BaseIO Unit := fun _ => pure ()) :
    IO (Parser.InputContext × Language.Lean.CommandParsedSnapshot × Command.State × MessageLog) := do
  let ictx := Parser.mkInputContext text "cand"
  let t ← Language.Lean.processCommands ictx {} st (old?.map fun o => (o.ictx, o.snap))
  let first := t.get
  onStart ((Language.toSnapshotTree first).children.forM (·.cancelRec))
  let rec last (s : Language.Lean.CommandParsedSnapshot) : Command.State :=
    match s.nextCmdSnap? with
    | some n => last n.get
    | none => s.elabSnap.resultSnap.get.cmdState
  let fin := last first
  let log := (Language.toSnapshotTree first).getAll.map (·.diagnostics.msgLog) |>.foldl (· ++ ·) {}
  return (ictx, first, fin, log)

/-- `none` if `text` is exactly one command, otherwise the reason. -/
def parseOne (st : Command.State) (text : String) : Option String := Id.run do
  let some scope := st.scopes.head? | return some "scope"
  let ictx := Parser.mkInputContext text "cand"
  let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let (_, ps, log) := Parser.parseCommand ictx pmctx {} {}
  if log.hasErrors then return some "parse"
  let (stx, _, log) := Parser.parseCommand ictx pmctx ps {}
  if log.hasErrors || !Parser.isTerminalCommand stx then return some "parse rest"
  return none

/-- Arguments of a type: name, bracket, the earlier arguments that its type mentions, the type as Lean
prints it; the last entry is the conclusion. -/
def argsJson (ty : Expr) : MetaM Json := Meta.forallTelescope ty fun xs r => do
  let mut out := #[]
  let pp (e : Expr) : MetaM String := try pure (toString (← PrettyPrinter.ppExpr e)) catch _ => pure "?"
  let ids := xs.map (·.fvarId!)
  let dep (e : Expr) : List Nat :=
    let fv := (collectFVars {} e).fvarSet
    (List.range xs.size).filter fun d => fv.contains ids[d]!
  for x in xs do
    let d ← x.fvarId!.getDecl
    let k := match d.binderInfo with | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
    out := out.push (Json.arr #[d.userName.eraseMacroScopes.toString, toJson (k : Nat), toJson (dep d.type), ← pp d.type])
  out := out.push (Json.arr #["", toJson (9 : Nat), toJson (dep r), ← pp r])
  return Json.arr out

def argsOf (env : Environment) (ty : Expr) : IO Json := do
  let opts : Options := (({} : Options).set `pp.maxSteps (3000 : Nat)).set `format.width (1000000 : Nat)
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 100000000, options := opts }
  let act : CoreM Json := (argsJson ty).run' {} {}
  let r ← (act.toIO ctx { env }).toBaseIO
  return match r with
    | .ok (j, _) => j
    | .error _ => Json.null

def checkText (st : Command.State) (text : String) (old? : Option Base) (hb : Nat)
    (expected : Array ConstantInfo) (proofs : NameSet) (single := false) (allowSorry := false)
    (env0? : Option Environment := none) (onStart : BaseIO Unit → BaseIO Unit := fun _ => pure ()) (quiet := false) : IO Json := do
  let t0 ← IO.monoMsNow
  if single then
    if let some e := parseOne st text then
      return Json.mkObj [("ok", false), ("ms", (← IO.monoMsNow) - t0), ("parse", true), ("err", toJson #[e])]
  let (_, _, fin, log) ← runText (withHeartbeats st hb) text old? onStart
  let errs ← errorsOf log (allowSorry := allowSorry) (quiet := quiet)
  let ms := (← IO.monoMsNow) - t0
  if errs.size > 0 then
    return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson errs)]
  for c in expected do
    match fin.env.find? c.name with
    | none =>
      -- lemmas that Lean makes on demand inside a proof
      if allowSorry then
        if let .str _ l := c.name then
          if l.startsWith "eq_" || l == "congr_simp" || l.startsWith "hcongr_" || l.startsWith "match_" || l == "injEq" then continue
      return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson #[s!"missing {c.name}"])]
    | some d =>
      unless sameConst c d (proofs.contains c.name) do
        if let (.defnInfo x, .defnInfo y, some env0) := (c, d, env0?) then
          if x.levelParams == y.levelParams && x.type == y.type && sameArgs x.type y.type && ((sameBi x.type y.type).run' {}).run then
            if ← sameValue env0 fin.env x.value y.value then continue
        return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson #[s!"changed {c.name}"]), ("name", c.name.toString),
          ("old", ← argsOf fin.env c.type), ("new", ← argsOf fin.env d.type)]
  return Json.mkObj [("ok", true), ("ms", ms)]

partial def treeJson (s : Syntax) : Json :=
  match s with
  | .node _ k args =>
    let a := args.filter fun x => (x.getPos? (canonicalOnly := false)).isSome
    match s.getPos?, s.getTailPos? with
    | some b, some e =>
      Json.arr <| #[Json.str k.toString, b.byteIdx, e.byteIdx] ++ a.map treeJson
    | _, _ => Json.null
  | .atom _ v =>
    Json.arr #["", (s.getPos?.getD 0).byteIdx, (s.getTailPos?.getD 0).byteIdx, Json.str v]
  | .ident _ raw _ _ =>
    Json.arr #["ident", (s.getPos?.getD 0).byteIdx, (s.getTailPos?.getD 0).byteIdx,
      Json.str raw.toString]
  | .missing => Json.null

/-! ### Goals recorded in the info trees -/

structure Step where
  ci : ContextInfo
  ti : TacticInfo

structure TNode where
  ci : ContextInfo
  ti : TermInfo

structure Recorded where
  steps : Array Step := #[]
  idents : Array TNode := #[]
  terms : Array TNode := #[]

partial def treesOf (s : Language.Lean.CommandParsedSnapshot) (acc : Array InfoTree := #[]) : Array InfoTree :=
  let acc := match s.elabSnap.infoTreeSnap.get.infoTree? with
    | some t => acc.push t
    | none => acc
  match s.nextCmdSnap? with
  | some n => treesOf n.get acc
  | none => acc

/-- Is this piece of syntax from the text itself (and not from a `variable` line elsewhere)? -/
def ofText (text : String) (i : SourceInfo) : Bool :=
  match i with
  | .original l .. => l.str == text
  | _ => false

def collect (text : String) (ts : Array InfoTree) : Recorded := Id.run do
  let mut out : Recorded := {}
  for t in ts do
    out := t.foldInfo (init := out) fun ci i r =>
      match i with
      | .ofTacticInfo ti =>
        if ofText text ti.stx.getHeadInfo then { r with steps := r.steps.push { ci, ti } } else r
      | .ofTermInfo ti =>
        match ti.stx with
        | .ident i .. => if ofText text i then { r with idents := r.idents.push { ci, ti } } else r
        | .node .. =>
          if ofText text ti.stx.getHeadInfo && !ti.isBinder then { r with terms := r.terms.push { ci, ti } } else r
        | _ => r
      | _ => r
  return out

def rng (s : Syntax) : Nat × Nat := ((s.getPos?.getD 0).byteIdx, (s.getTailPos?.getD 0).byteIdx)

/-! A goal as closed data: names, types and values of the hypotheses and the target, with hypotheses
and metavariables given by their position. -/

abbrev GoalKey := Array (Name × Expr × Option Expr) × Expr

def normE (ms : Array MVarId) (e : Expr) : Expr :=
  let e := if e.hasLevelMVar then e.replaceLevel fun l => if l.isMVar then some (.param `lvl) else none else e
  if e.hasExprMVar then e.replace fun
    | .mvar m => some (.const (.num `mv (ms.idxOf m)) [])
    | _ => none
  else e

def goalKeys (gs : List MVarId) : MetaM (Array GoalKey) := do
  let mut st : CollectMVars.State := {}
  let mut raw : Array GoalKey := #[]
  for g in gs do
    let d ← g.getDecl
    let mut fvs := #[]
    let mut hs := #[]
    for ld in d.lctx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      let v ← match ld.value? with
        | some v => some <$> instantiateMVars v
        | none => pure none
      let n := if ld.userName.hasMacroScopes then `_ else ld.userName
      let ty := ty.abstractRange fvs.size fvs
      let v := v.map (·.abstractRange fvs.size fvs)
      st := ty.collectMVars st
      if let some v := v then st := v.collectMVars st
      hs := hs.push (n, ty, v)
      fvs := fvs.push ld.toExpr
    let t := (← instantiateMVars d.type).abstractRange fvs.size fvs
    st := t.collectMVars st
    raw := raw.push (hs, t)
  let ms := st.result
  return raw.map fun (hs, t) => (hs.map fun (n, ty, v) => (n, normE ms ty, v.map (normE ms)), normE ms t)

/-- What differs between two goal lists: "" if nothing. -/
def keyDiff (a b : Array GoalKey) : String := Id.run do
  if a.size != b.size then return s!"goals {a.size}/{b.size}"
  for (h1, t1) in a, (h2, t2) in b do
    unless t1 == t2 do return "target"
    unless h1.size == h2.size do return s!"hyps {h1.size}/{h2.size}"
    for (n1, y1, v1) in h1, (n2, y2, v2) in h2 do
      unless n1 == n2 do return "names"
      unless y1 == y2 do return "hyp type"
      unless v1 == v2 do return "value"
  return ""

def parseSeq (env : Environment) (input : String) : Except String Syntax :=
  let p := Parser.andthenFn Parser.whitespace Parser.Tactic.tacticSeq.fn
  let ictx := Parser.mkInputContext input "run"
  let s := p.run ictx { env, options := {} } (Parser.getTokenTable env) (Parser.mkParserState input)
  if !s.allErrors.isEmpty then .error "parse"
  else if ictx.atEnd s.pos then .ok s.stxStack.back
  else .error "parse"

def runSeq (gs : List MVarId) (stx : Syntax) : MetaM (List MVarId) := do
  let some g := gs.head? | throwError "no goals"
  let go : TermElabM (List MVarId) := Term.withoutErrToSorry <| Term.withSynthesize <| g.withContext do
    let x : Tactic.TacticM (List MVarId) := do
      Tactic.withoutRecover (Tactic.evalTactic stx)
      Tactic.getUnsolvedGoals
    let (r, _) ← (x { elaborator := .anonymous }).run { goals := gs }
    return r
  go.run' {} {}

/-- Run `x` where `ci` and `mctx` say, with a heartbeat limit (in thousands). -/
def within {α} (tk : IO.CancelToken) (ci : ContextInfo) (mctx : MetavarContext) (lctx : LocalContext) (hb : Nat) (x : MetaM α) :
    IO (Except String α) := do
  let ci := { ci with mctx }
  let act : MetaM α := do
    let h0 ← IO.getNumHeartbeats
    withTheReader Core.Context (fun c => { c with
        cancelTk? := some tk, maxHeartbeats := hb * 1000, initHeartbeats := h0, maxRecDepth := Lean.maxRecDepth.get ci.options }) x
  -- the text of an error can take very long to write out, so it is never made
  let act : MetaM (Except String α) := do try return .ok (← act) catch _ => return .error "error"
  match ← (ci.runMetaM lctx act).toBaseIO with
  | .ok a => return a
  | .error e => return .error (toString e)

def ppE (e : Expr) : MetaM String := do
  let stx ← Meta.Tactic.TryThis.delabToRefinableSyntax e
  return (← PrettyPrinter.ppTerm stx).pretty 100000

def fail (ms : Nat) (why : String) : Json := Json.mkObj [("ok", false), ("ms", ms), ("why", why)]

/-- The metavariables in the statements and hypotheses of the goals. -/
def openMVars (gs : List MVarId) : MetaM (Array MVarId) := do
  let mut st : CollectMVars.State := {}
  for g in gs do
    let d ← g.getDecl
    st := (← instantiateMVars d.type).collectMVars st
    for ld in d.lctx do
      if ld.isImplementationDetail then continue
      st := (← instantiateMVars ld.type).collectMVars st
      if let some v := ld.value? then st := (← instantiateMVars v).collectMVars st
  return st.result.filter fun m => !gs.contains m

/-- Did the metavariables `ms` get other values than in `mctx`? -/
def otherValues (ms : Array MVarId) (mctx : MetavarContext) : MetaM Bool := do
  for m in ms do
    let a ← instantiateMVars (mkMVar m)
    let b ← Meta.withMCtx mctx (instantiateMVars (mkMVar m))
    unless a == b do
      let a := if a.hasLevelMVar then a.replaceLevel fun l => if l.isMVar then some (.param `lvl) else none else a
      let b := if b.hasLevelMVar then b.replaceLevel fun l => if l.isMVar then some (.param `lvl) else none else b
      unless a == b do return true
  return false

/-- Run the tactics `text` where step `s` started.  With `after` they must leave exactly these goals,
otherwise they must close the first goal and leave the others alone. -/
def localCheck (tk : IO.CancelToken) (s : Step) (e? : Option Step) (after : Option (Array GoalKey)) (text : String) (hb : Nat) : IO Json := do
  let t0 ← IO.monoMsNow
  let stx ← match parseSeq s.ci.env text with
    | .ok stx => pure stx
    | .error _ => return fail 0 "parse"
  let gs := s.ti.goalsBefore
  let r ← within tk s.ci s.ti.mctxBefore {} hb do
    let ms ← openMVars gs
    let rest ← runSeq gs stx
    if (← getThe Core.State).messages.hasErrors then throwError "logged errors"
    if let some e := e? then
      if ms.size > 0 then
        if ← otherValues ms e.ti.mctxAfter then return "metavariables"
    match after with
    | some keys => return keyDiff (← goalKeys rest) keys
    | none =>
      let mut others := []
      for g in gs.tail do
        unless ← g.isAssigned <||> g.isDelayedAssigned do others := others ++ [g]
      return if rest == others then "" else s!"goals {rest.length}/{others.length}"
  let ms := (← IO.monoMsNow) - t0
  match r with
  | .ok "" => return Json.mkObj [("ok", true), ("ms", ms)]
  | .ok d => return Json.mkObj [("ok", false), ("ms", ms), ("why", "diff"), ("diff", d)]
  | .error e => return Json.mkObj [("ok", false), ("ms", ms), ("why", "error"), ("err", (e.take 160).toString)]

/-- Run `x` with its own heartbeat limit (in thousands); when it fails the state is as before. -/
def limited {α} (hb : Nat) (x : MetaM α) : MetaM (Option α) := do
  let st ← saveState
  let r ← tryCatchRuntimeEx (do
      let h0 ← IO.getNumHeartbeats
      let a ← withTheReader Core.Context (fun c => { c with maxHeartbeats := hb * 1000, initHeartbeats := h0 }) x
      if (← getThe Core.State).messages.hasErrors then return none
      return some a) (fun _ => return none)
  if r.isNone then st.restore
  return r

/-- `cases x`, `induction x` for the variables and hypotheses of an inductive type. -/
def caseTexts (g : MVarId) : MetaM (Array String) := g.withContext do
  let mut out := #[]
  let tgt ← instantiateMVars (← g.getType)
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.userName.hasMacroScopes || d.isLet then continue
    let s := d.userName.toString
    if s == "this" then continue
    let ty ← try Meta.whnfR (← instantiateMVars d.type) catch _ => continue
    let .const n _ := ty.getAppFn | continue
    let some (.inductInfo i) := (← getEnv).find? n | continue
    if isClass (← getEnv) n then continue
    if i.ctors.length > 6 || i.ctors.length == 0 then continue
    let prop ← try Meta.isProp ty catch _ => continue
    if !prop && !tgt.containsFVar d.fvarId then continue
    if n == ``Eq then
      out := out.push s!"subst {s}"
    else if n == ``LE.le || n == ``LT.lt then continue
    else
      out := out.push s!"cases {s}"
      if i.isRec || n == ``Nat then out := out.push s!"induction {s}"
  return if out.size > 12 then out.extract (out.size - 12) out.size else out

/-- Pairs of a first step and closing steps for each goal that it leaves. -/
def pairs (tk : IO.CancelToken) (s : Step) (openers closers : Array String) (hb1 hb2 budget : Nat) (cs : Bool) : IO Json := do
  let t0 ← IO.monoMsNow
  let env := s.ci.env
  let cl := closers.filterMap fun c => match parseSeq env c with
    | .ok stx => some (c, stx)
    | .error _ => none
  let r : Except String (Array Json × Nat × Nat) ← within tk s.ci s.ti.mctxBefore {} 100000000 do
    let gs := s.ti.goalsBefore
    let some g := gs.head? | throwError "no goal"
    let ms ← openMVars gs
    if ms.size > 0 then return (#[], 0, 0)
    let mut seen := #[← goalKeys [g]]
    let mut hits : Array Json := #[]
    let mut opened := 0
    let mut n := 0
    let more ← if cs then caseTexts g else pure #[]
    for o in openers ++ more do
      if (← IO.monoMsNow) - t0 > budget then break
      let .ok stx := parseSeq env o | continue
      n := n + 1
      let st ← saveState
      let some rest ← limited hb1 (runSeq [g] stx) | continue
      if rest.length > 8 then st.restore; continue
      if rest.isEmpty then
        hits := hits.push (Json.arr #[o, Json.arr #[]]); st.restore; continue
      let some ks ← limited 100000 (goalKeys rest) | st.restore; continue
      if seen.any fun k => keyDiff ks k == "" then st.restore; continue
      seen := seen.push ks; opened := opened + 1
      let mut done := #[]
      let mut ok := true
      for g' in rest do
        if ← g'.isAssigned <||> g'.isDelayedAssigned then continue
        let mut found := false
        for (c, cstx) in cl do
          if (← IO.monoMsNow) - t0 > budget then break
          if let some true ← limited hb2 (do let l ← runSeq [g'] cstx; if l.isEmpty then return true else throwError "open") then
            done := done.push (Json.str c); found := true; break
        unless found do ok := false; break
      if ok then hits := hits.push (Json.arr #[o, Json.arr done])
      st.restore
    return (hits, n, opened)
  let ms := (← IO.monoMsNow) - t0
  match r with
  | .ok (hits, n, opened) => return Json.mkObj [("ok", decide (hits.size > 0)), ("ms", ms), ("hits", Json.arr hits), ("n", n), ("opened", opened)]
  | .error e => return Json.mkObj [("ok", false), ("ms", ms), ("err", (e.take 160).toString)]

/-- A fresh goal for the statement that the term proves. -/
def goalOf (t : TNode) : MetaM MVarId := do
  let ty ← match t.ti.expectedType? with
    | some y => do
      let y ← instantiateMVars y
      if y.hasExprMVar then instantiateMVars (← Meta.inferType t.ti.expr) else pure y
    | none => instantiateMVars (← Meta.inferType t.ti.expr)
  if ty.hasExprMVar then throwError "open type"
  return (← Meta.mkFreshExprSyntheticOpaqueMVar ty).mvarId!

def termClose (tk : IO.CancelToken) (t : TNode) (text : String) (hb : Nat) : IO Json := do
  let t0 ← IO.monoMsNow
  let stx ← match parseSeq t.ci.env text with
    | .ok stx => pure stx
    | .error _ => return fail 0 "parse"
  let r ← within tk t.ci t.ci.mctx t.ti.lctx hb do
    let g ← goalOf t
    let rest ← runSeq [g] stx
    if (← getThe Core.State).messages.hasErrors then throwError "logged errors"
    return rest.isEmpty
  let ms := (← IO.monoMsNow) - t0
  match r with
  | .ok b => return Json.mkObj [("ok", b), ("ms", ms)]
  | .error e => return Json.mkObj [("ok", false), ("ms", ms), ("why", "error"), ("err", (e.take 160).toString)]

def searchGoal (g0 : MVarId) : MetaM (Array String) := do
  let go (g : MVarId) (pre : String) : MetaM (Array String) := g.withContext do
    let mut out := #[]
    let r ← Meta.LibrarySearch.librarySearch g (collectAll := true) (leavePercentHeartbeats := 20)
    match r with
    | none => out := out.push (pre ++ (← ppE (← instantiateMVars (mkMVar g)).headBeta))
    | some sols =>
      for (rest, mctx) in sols do
        if rest.isEmpty then
          let s ← Meta.withMCtx mctx do ppE (← instantiateMVars (mkMVar g)).headBeta
          out := out.push (pre ++ s)
    return out
  let ty ← Meta.whnfR (← g0.getType)
  if ty.isForall then
    let n := (← Meta.forallTelescopeReducing ty fun xs _ => pure xs.size)
    let names := (List.range n).map fun i => Name.mkSimple s!"h{i}'"
    let (_, g) ← g0.introN n names
    go g ("intro " ++ " ".intercalate (names.map toString) ++ "; exact ")
  else
    go g0 "exact "

def searchJson (t0 : Nat) (r : Except String (Array String)) : IO Json := do
  let ms := (← IO.monoMsNow) - t0
  match r with
  | .ok a => return Json.mkObj [("ok", decide (a.size > 0)), ("ms", ms), ("terms", toJson a)]
  | .error e => return Json.mkObj [("ok", false), ("ms", ms), ("err", (e.take 160).toString)]

def searchStep (tk : IO.CancelToken) (env : Environment) (s : Step) (hb : Nat) : IO Json := do
  let t0 ← IO.monoMsNow
  let some g := s.ti.goalsBefore.head? | return fail 0 "no goal"
  searchJson t0 (← within tk { s.ci with env } s.ti.mctxBefore {} hb <| g.withContext do
    searchGoal (← Meta.mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← g.getType))).mvarId!)

def searchTerm (tk : IO.CancelToken) (env : Environment) (t : TNode) (hb : Nat) : IO Json := do
  let t0 ← IO.monoMsNow
  searchJson t0 (← within tk { t.ci with env } t.ci.mctx t.ti.lctx hb do searchGoal (← goalOf t))

def stepsJson (steps : Array Step) : Json := Id.run do
  let mut ids : Std.HashMap Name Nat := {}
  let mut out := #[]
  for s in steps do
    let mut a := #[]
    let mut b := #[]
    for g in s.ti.goalsBefore do
      if s.ti.mctxBefore.eAssignment.contains g then continue
      unless ids.contains g.name do ids := ids.insert g.name ids.size
      a := a.push (toJson (ids.getD g.name 0))
    for g in s.ti.goalsAfter do
      if s.ti.mctxAfter.eAssignment.contains g then continue
      unless ids.contains g.name do ids := ids.insert g.name ids.size
      b := b.push (toJson (ids.getD g.name 0))
    let (x, y) := rng s.ti.stx
    out := out.push <| Json.arr #[x, y, s.ti.stx.getKind.toString, Json.arr a, Json.arr b]
  return Json.arr out

/-- Which recorded terms are proofs, by index. -/
def proofTerms (ts : Array TNode) : IO Json := do
  let mut out := #[]
  for h : i in [0:ts.size] do
    let t := ts[i]
    let r ← (t.ci.runMetaM t.ti.lctx (do Meta.isProof t.ti.expr)).toBaseIO
    if let .ok true := r then
      let (x, y) := rng t.ti.stx
      out := out.push <| Json.arr #[x, y, t.ti.stx.getKind.toString, i]
  return Json.arr out

/-- Every name of the text: the constant it stands for (or ""), and the head of its type. -/
def identsJson (ts : Array TNode) : IO Json := do
  let mut out := #[]
  for t in ts do
    let r ← (t.ci.runMetaM t.ti.lctx (do
      let e ← instantiateMVars t.ti.expr
      let ty ← Meta.whnfR (← instantiateMVars (← Meta.inferType e))
      let hd := match ty.getAppFn with
        | .const n _ => n.toString
        | .forallE .. => "→"
        | _ => ""
      let p ← Meta.isProp ty
      let c := match e.getAppFn with
        | .const n _ => n.toString
        | _ => ""
      return (c, hd, p))).toBaseIO
    let (x, y) := rng t.ti.stx
    if let .ok (c, hd, p) := r then
      out := out.push <| Json.arr #[x, y, c, hd, p, t.ti.isBinder]
  return Json.arr out

/-- For each place (start, end, constant) of the text: the largest application of that constant around it,
with the names and brackets of its parameters and the arguments as they are there. -/
def usesJson (r : Recorded) (spots : Array (Nat × Nat × Name)) : IO Json := do
  let tk0 ← IO.CancelToken.new
  let mut out := #[]
  for (a, b, n) in spots do
    let mut best : Option (Nat × Nat × TNode × Expr) := none
    let mut full : Option (TNode × Expr) := none        -- the constant with the most arguments, also inside a larger term
    for t in r.terms ++ r.idents do
      let (x, y) := rng t.ti.stx
      if x ≤ a && b ≤ y then
        let e ← within tk0 t.ci t.ci.mctx t.ti.lctx 20000 (do
          let e ← instantiateMVars t.ti.expr
          return e.consumeMData.headBeta.consumeMData)
        if let .ok e := e then
          if e.getAppFn.isConstOf n then
            let better := match best with
              | none => true
              | some (x', y', _, e') => y - x > y' - x' || (y - x == y' - x' && e.getAppNumArgs > e'.getAppNumArgs)
            if better then best := some (x, y, t, e)
          if let some e1 := e.find? (fun z => z.isApp && z.getAppFn.isConstOf n && !z.hasLooseBVars) then
            let more := match full with
              | none => true
              | some (_, e') => e1.getAppNumArgs > e'.getAppNumArgs
            if more then full := some (t, e1)
    if best.isNone then
      if let some (t, e) := full then best := some (a, b, t, e)
    if let some (x, y, _, e) := best then
      if let some (t, e') := full then
        if e'.getAppNumArgs > e.getAppNumArgs then best := some (x, y, t, e')
    match best with
    | none => out := out.push Json.null
    | some (x, y, t, e) =>
      let j ← within tk0 t.ci t.ci.mctx t.ti.lctx 200000 (do
        let mut ps : Array (String × Nat) := #[]
        let mut ty := (← getConstInfo n).type
        repeat
          match ty with
          | .forallE m _ c bi =>
            ps := ps.push (m.eraseMacroScopes.toString, match bi with | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3)
            ty := c
          | .mdata _ c => ty := c
          | _ => break
        let mut js := #[]
        let args := e.getAppArgs
        for h : i in [0:args.size] do
          let v := (← instantiateMVars args[i]).consumeMData
          let (nm, k) := ps[i]?.getD ("", 0)
          if v.isFVar then
            let d ← v.fvarId!.getDecl
            js := js.push (Json.arr #[nm, k, (1 : Nat), toString d.userName.eraseMacroScopes, d.userName.hasMacroScopes])
          else
            let s ← try ppE v catch _ => pure "?"
            js := js.push (Json.arr #[nm, k, (0 : Nat), s, v.hasExprMVar])
        let ns := (← getLCtx).foldl (init := #[]) fun ns d => if d.isImplementationDetail then ns else ns.push (Json.str (toString d.userName.eraseMacroScopes))
        return Json.mkObj [("a", x), ("b", y), ("kind", t.ti.stx.getKind.toString), ("args", Json.arr js), ("np", ps.size), ("ctx", Json.arr ns),
          ("exp", t.ti.expectedType?.isSome)])
      match j with
      | .ok j => out := out.push j
      | .error e => out := out.push (Json.str e)
  return Json.arr out

/-- Does `n` occur in `e`?  With a memo over the shared parts. -/
partial def occursIn (n : Name) (e : Expr) : StateM (Std.HashMap Expr Bool) Bool := do
  match e with
  | .const m _ => return m == n
  | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. =>
    if let some b := (← get)[e]? then return b
    let b ← match e with
      | .app f a => occursIn n f <||> occursIn n a
      | .lam _ t b _ => occursIn n t <||> occursIn n b
      | .forallE _ t b _ => occursIn n t <||> occursIn n b
      | .letE _ t v b _ => occursIn n t <||> occursIn n v <||> occursIn n b
      | .mdata _ x => occursIn n x
      | .proj _ _ x => occursIn n x
      | _ => pure false
    modify (·.insert e b)
    return b
  | _ => return false

/-- The arguments of an application, with the names and brackets of the parameters, as they are in this context. -/
def argList (n : Name) (e : Expr) : MetaM Json := do
  let mut ps : Array (String × Nat) := #[]
  let mut ty := (← getConstInfo n).type
  repeat
    match ty with
    | .forallE m _ c bi =>
      ps := ps.push (m.eraseMacroScopes.toString, match bi with | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3)
      ty := c
    | .mdata _ c => ty := c
    | _ => break
  let mut js := #[]
  let args := e.getAppArgs
  for h : i in [0:args.size] do
    let v := (← instantiateMVars args[i]).consumeMData
    let (nm, k) := ps[i]?.getD ("", 0)
    if v.isFVar then
      let d ← v.fvarId!.getDecl
      js := js.push (Json.arr #[nm, k, (1 : Nat), toString d.userName.eraseMacroScopes, d.userName.hasMacroScopes])
    else
      let s ← try ppE v catch _ => pure "?"
      js := js.push (Json.arr #[nm, k, (0 : Nat), s, v.hasExprMVar])
  return Json.arr js

/-- The applications of `n` in the finished proofs and values `cs` (at most 6), each with the arguments as they are there. -/
partial def occurrences (n : Name) (cs : Array ConstantInfo) : MetaM (Array Json) := do
  let out ← IO.mkRef (#[] : Array Json)
  let memo ← IO.mkRef ({} : Std.HashMap Expr Bool)
  let has (e : Expr) : MetaM Bool := do
    let (b, m) := (occursIn n e).run (← memo.get)
    memo.set m
    return b
  let rec go (e : Expr) : MetaM Unit := do
    if (← out.get).size ≥ 6 then return
    unless ← has e do return
    match e with
    | .app .. =>
      let f := e.getAppFn
      if f.isConstOf n then out.modify (·.push (← argList n e)) else go f
      for a in e.getAppArgs do go a
    | .const .. => out.modify (·.push (Json.arr #[]))
    | .lam x t b bi => go t; Meta.withLocalDecl x bi t fun y => go (b.instantiate1 y)
    | .forallE x t b bi => go t; Meta.withLocalDecl x bi t fun y => go (b.instantiate1 y)
    | .letE x t v b _ => go t; go v; Meta.withLetDecl x t v fun y => go (b.instantiate1 y)
    | .mdata _ x => go x
    | .proj _ _ x => go x
    | _ => return
  for c in cs do
    if let some v := c.value? (allowOpaque := true) then go v
  out.get

/-! ### Projections instead of patterns -/

/-- The parts of `h` that the pattern `p` (a leaf is not an array, a tuple is an array) names: for a leaf its projections
`{"p": ".choose_spec.1"}`, for a tuple also its parts, two by two as Lean splits them. -/
partial def projTree (h : Expr) (pre : String) (p : Json) : MetaM Json := do
  let .arr l := p | return Json.mkObj [("p", pre), ("n", p)]
  if l.size == 0 then throwError "empty"
  let ty ← Meta.whnfD (← instantiateMVars (← Meta.inferType h))
  let .const c _ := ty.getAppFn | throwError "no parts"
  let rest (h' : Expr) (pre' : String) (l' : Array Json) : MetaM Json :=
    if l'.size == 1 then projTree h' pre' l'[0]! else projTree h' pre' (.arr l')
  if c == ``Nonempty then
    if l.size != 1 then throwError "Nonempty"
    let x ← Meta.mkAppOptM `Nonempty.some #[none, h]
    return Json.mkObj [("p", pre), ("c", Json.arr #[← projTree x (pre ++ ".some") l[0]!])]
  if c == ``Exists then
    if l.size < 2 then throwError "Exists"
    let x ← Meta.mkAppOptM ``Exists.choose #[none, none, h]
    let hx ← Meta.mkAppOptM ``Exists.choose_spec #[none, none, h]
    return Json.mkObj [("p", pre), ("c", Json.arr #[← projTree x (pre ++ ".choose") l[0]!, ← rest hx (pre ++ ".choose_spec") (l.extract 1 l.size)])]
  let some info := getStructureInfo? (← getEnv) c | throwError "no structure"
  let fs := info.fieldNames
  if l.size < fs.size then throwError "fields"
  let mut out := #[]
  for i in [0:fs.size] do
    let x ← Meta.mkProjection h fs[i]!
    let pr := s!"{pre}.{i+1}"
    if i + 1 < fs.size then out := out.push (← projTree x pr l[i]!) else out := out.push (← rest x pr (l.extract i l.size))
  return Json.mkObj [("p", pre), ("c", Json.arr out)]

/-- `projTree` for the term (or, with `ty`, for a proof of the statement) at the bytes a to b of the recorded text. -/
def pathsTerm (tk : IO.CancelToken) (r : Recorded) (a b : Nat) (ty : Bool) (p : Json) : IO (Except String Json) := do
  let mut err := "no term"
  for t in r.terms ++ r.idents do
    if rng t.ti.stx == (a, b) then
      let x ← within tk t.ci t.ci.mctx t.ti.lctx 100000 (do
        let e ← instantiateMVars t.ti.expr
        if ty then Meta.withLocalDeclD `h e fun h => projTree h "" p else projTree e "" p)
      match x with
      | .ok j => return .ok j
      | .error e => err := e
  return .error err

/-- `projTree` for the k-th variable that the goal before a step introduces. -/
def pathsIntro (tk : IO.CancelToken) (s : Step) (k : Nat) (p : Json) : IO (Except String Json) :=
  within tk s.ci s.ti.mctxBefore {} 100000 (do
    let some g := s.ti.goalsBefore.head? | throwError "no goal"
    g.withContext do
      Meta.forallTelescopeReducing (← instantiateMVars (← g.getType)) fun xs _ => do
        let some x := xs[k]? | throwError "fewer variables"
        projTree x "" p)

structure FileState where
  input : String
  cmds : Array Cmd

partial def load (path : String) (mod : Name) : IO FileState := do
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input path
  let (header, ps, msgs) ← Parser.parseHeader ictx
  let (env, msgs) ← processHeader header baseOpts msgs ictx (trustLevel := 1024) (leakEnv := true)
    (mainModule := mod)
  if msgs.hasErrors then
    for m in msgs.toList do IO.eprintln (← m.toString)
    throw <| IO.userError "header"
  let mut st := Command.mkState env {} baseOpts
  st := { st with infoState.enabled := true }
  let mut ps := ps
  let mut cmds : Array Cmd := #[]
  repeat
    let scope := st.scopes.head!
    let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (stx, ps', log) := Parser.parseCommand ictx pmctx ps {}
    if Parser.isTerminalCommand stx then break
    let t0 ← IO.monoMsNow
    let h0 ← IO.getNumHeartbeats
    let ctx : Command.Context := { cmdPos := ps.pos, fileName := path, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
    let r ← (((Command.withLoggingExceptions (Command.elabCommandTopLevel stx)) ctx).run { st with messages := log }).toBaseIO
    let after ← match r with
      | .ok (_, s) => pure s
      | .error _ => throw <| IO.userError "elaborator failed"
    let ms := (← IO.monoMsNow) - t0
    let hb := (← IO.getNumHeartbeats) - h0
    let errs ← errorsOf (log ++ after.messages)
    let after := { after with messages := {}, infoState := { enabled := true }, snapshotTasks := #[], traceState := {} }
    let (cs, k) := newConsts st.env after.env
    let proofs ← proofNames after.env cs
    let c : Cmd := {
      start := stx.getPos?.getD ps.pos, stop := stx.getTailPos?.getD ps'.pos
      before := st, after, stx, ms, hb, errs, consts := cs, proofs, internals := k }
    cmds := cmds.push c
    st := after
    ps := ps'
  return { input, cmds }

/-- Does `e` have the shape of `p`, where the metavariables of `p` stand for anything and universes do not matter? -/
partial def fits (p e : Expr) : Bool :=
  if p.getAppFn.isMVar then true else
  match p, e with
  | .mdata _ p, e => fits p e
  | p, .mdata _ e => fits p e
  | .app f a, .app g b => fits f g && fits a b
  | .lam _ t b _, .lam _ u c _ => fits t u && fits b c
  | .forallE _ t b _, .forallE _ u c _ => fits t u && fits b c
  | .proj _ i s, .proj _ j t => i == j && fits s t
  | .const n _, .const m _ => n == m
  | .sort _, .sort _ => true
  | p, e => p == e

/-- The section variables in scope at a command (name, bracket, the variables that the type mentions) and,
for each constant that the command declares, which of them became arguments and the arguments after them. -/
def ctxJson (i : Nat) (c : Cmd) : IO Json := do
  let ctx : Command.Context := { fileName := "ctx", fileMap := default, snap? := none, cancelTk? := none }
  let bi (b : BinderInfo) : Nat := match b with
    | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
  let act : Command.CommandElabM Json := Command.runTermElabM fun vars => do
    let mut vs := #[]
    for v in vars do
      let d ← v.fvarId!.getDecl
      let ty ← instantiateMVars d.type
      let fv := (collectFVars {} ty).fvarSet
      let deps := (List.range vars.size).filter fun j => fv.contains vars[j]!.fvarId!
      let pp ← try pure (toString (← PrettyPrinter.ppExpr ty)) catch _ => pure ""
      vs := vs.push <| Json.arr #[d.userName.eraseMacroScopes.toString, bi d.binderInfo, toJson deps, d.isLet, pp]
    let mut cs := #[]
    for k in c.consts do
      let env := c.after.env
      let some k := env.find? k.name | continue
      let mut ty := k.type
      let mut inc := #[]
      for h : j in [0:vars.size] do
        let v := vars[j]
        let d ← v.fvarId!.getDecl
        let nm := d.userName.eraseMacroScopes
        let mut hidden := false                 -- a later variable with this name hides it
        if d.binderInfo != .instImplicit then
          for j' in [j+1:vars.size] do
            let e ← vars[j']!.fvarId!.getDecl
            if e.userName.eraseMacroScopes == nm && e.binderInfo != .instImplicit then hidden := true
        if hidden then continue
        if let .forallE n t b _ := ty then
          -- universe names may differ, and a type that is not written down is still open here
          if n.eraseMacroScopes == d.userName.eraseMacroScopes && fits (← instantiateMVars d.type) t then
            inc := inc.push j
            ty := b.instantiate1 v
      let mut rest := #[]
      let mut t := ty
      repeat
        match t with
        | .forallE n _ b x => rest := rest.push (Json.arr #[n.eraseMacroScopes.toString, bi x]); t := b
        | _ => break
      cs := cs.push <| Json.mkObj [("name", k.name.toString), ("inc", toJson inc), ("rest", Json.arr rest),
        ("args", ← argsOf env k.type)]
    return Json.mkObj [("vars", Json.arr vs), ("consts", Json.arr cs)]
  let r ← ((act ctx).run { c.before with messages := {} }).toBaseIO
  match r with
  | .ok (j, _) => return (j.setObjVal! "i" i).setObjVal! "op" "ctx"
  | .error _ => return Json.mkObj [("op", "ctx"), ("i", i), ("vars", Json.null)]

def cmdJson (i : Nat) (c : Cmd) : Json := Json.mkObj [
  ("i", i), ("start", c.start.byteIdx), ("stop", c.stop.byteIdx), ("ms", c.ms), ("hb", c.hb),
  ("kind", c.stx.getKind.toString), ("errs", toJson c.errs),
  ("consts", toJson (c.consts.map (·.name.toString))),
  ("proofs", toJson (c.proofs.toList.map (·.toString)))]

end Golf

open Golf in
unsafe def main (args : List String) : IO Unit := do
  let [path, mod] := args | throw <| IO.userError "usage: Golf FILE MODULE"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  for k in [``Parser.Term.app, ``Parser.Term.dotIdent, ``Parser.Term.pipeProj, ``Parser.Term.proj, ``Parser.Term.explicit, ``Parser.Term.explicitUniv] do
    Term.termElabAttribute.addBuiltin k ``quickDot quickDot
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let lock ← Std.BaseMutex.new
  let say (j : Json) : IO Unit := do
    lock.lock
    try
      stdout.putStr (j.compress ++ "\n")
      stdout.flush
    finally lock.unlock
  let t0 ← IO.monoMsNow
  let f ← load path mod.toName
  say <| Json.mkObj [("op", "loaded"), ("n", f.cmds.size), ("ms", (← IO.monoMsNow) - t0),
    ("errors", (f.cmds.filter (·.errs.size > 0)).size)]
  let bases ← IO.mkRef (∅ : Std.HashMap Nat Base)
  let recs ← IO.mkRef ({} : Std.HashMap Nat Recorded)
  let keys ← IO.mkRef ({} : Std.HashMap (Nat × Nat) (Array GoalKey))
  -- requests that are running: until when, and how to stop them
  let running ← IO.mkRef ({} : Std.HashMap Nat (Nat × BaseIO Unit))
  discard <| IO.asTask (prio := .dedicated) do
    repeat
      IO.sleep 100
      let now ← IO.monoMsNow
      for (id, (t, stop)) in (← running.get).toList do
        if t < now then
          running.modify (·.erase id)
          stop
  let bgStop (id limit : Nat) (x : IO.CancelToken → (BaseIO Unit → BaseIO Unit) → IO Json) : IO Unit := do
    let tk ← IO.CancelToken.new
    let t0 ← IO.monoMsNow
    let limit := if limit == 0 then 3600000 else limit
    running.modify (·.insert id (t0 + limit, tk.set))
    let onStart (stop : BaseIO Unit) : BaseIO Unit := do
      running.modify (·.insert id (t0 + limit, do tk.set; stop))
    discard <| IO.asTask (prio := .dedicated) do
      let r ← try x tk onStart catch e => pure <| Json.mkObj [("ok", false), ("err", toJson #[toString e])]
      running.modify (·.erase id)
      let t1 ← IO.monoMsNow
      let late ← tk.isSet
      let r := if late then Json.mkObj [("ok", false), ("ms", t1 - t0), ("why", "time")] else r
      say (r.setObjVal! "id" id)
  let bg (id : Nat) (x : IO Json) : IO Unit := bgStop id 0 fun _ _ => x
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok j := Json.parse line | say (Json.mkObj [("op", "badjson")]); continue
    let op := (j.getObjValAs? String "op").toOption.getD ""
    let nat (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
    let text := (j.getObjValAs? String "text").toOption.getD ""
    match op with
    | "quit" => break
    | "cmds" =>
      for h : i in [0:f.cmds.size] do say (cmdJson i f.cmds[i])
      say <| Json.mkObj [("op", "end")]
    | "ctx" =>
      for h : i in [0:f.cmds.size] do
        if f.cmds[i].consts.size > 0 then say (← ctxJson i f.cmds[i])
      say <| Json.mkObj [("op", "end")]
    | "tree" =>
      let some c := f.cmds[nat "i"]? | continue
      say <| Json.mkObj [("op", "tree"), ("i", nat "i"), ("tree", treeJson c.stx)]
    | "base" =>             -- elaborate the text and record its goals, names and proofs
      let i := nat "i"
      let some c := f.cmds[i]? | say (Json.mkObj [("id", nat "id"), ("ok", false)]); continue
      let h := nat "hb"
      bg (nat "id") do
        let t0 ← IO.monoMsNow
        let (ictx, snap, _, log) ← runText (withHeartbeats c.before h) text none
        let errs ← errorsOf log
        let ms := (← IO.monoMsNow) - t0
        if errs.isEmpty then
          bases.modify (·.insert i { text, ictx, snap })
          let r := collect text (treesOf snap)
          recs.modify (·.insert i r)
          keys.modify (·.filter fun k _ => k.1 != i)
          let scope := c.before.scopes.head!
          let pmctx := { env := c.before.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
          let (stx, _, _) := Parser.parseCommand (Parser.mkInputContext text "cand") pmctx {} {}
          return Json.mkObj [("ok", true), ("ms", ms), ("steps", stepsJson r.steps), ("terms", ← proofTerms r.terms),
            ("idents", ← identsJson r.idents), ("tree", treeJson stx)]
        else return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson errs)]
    | "uses" =>             -- where constants are used in the text given to `base`
      let r := (← recs.get).getD (nat "i") {}
      let sp := (j.getObjValAs? (Array (Nat × Nat × String)) "spots").toOption.getD #[]
      bg (nat "id") do
        return Json.mkObj [("ok", true), ("uses", ← usesJson r (sp.map fun (a, b, n) => (a, b, n.toName)))]
    | "hdr" =>              -- the variables in scope where the proof (bytes a to b of the text given to `base`) begins
      let r := (← recs.get).getD (nat "i") {}
      let a := nat "a"
      let b := nat "b"
      bg (nat "id") do
        let mut best : Option (Nat × Nat × ContextInfo × MetavarContext × LocalContext) := none
        for s in r.steps do
          let (x, y) := rng s.ti.stx
          if a ≤ x && y ≤ b then
            if let some d := s.ti.goalsBefore.head?.bind s.ti.mctxBefore.findDecl? then
              let better := match best with
                | none => true
                | some (x', y', _) => x < x' || (x == x' && y > y')
              if better then best := some (x, y, s.ci, s.ti.mctxBefore, d.lctx)
        let mut own := false
        for t in r.terms ++ r.idents do
          if !own && rng t.ti.stx == (a, b) && nat "by" == 0 then
            best := some (a, b, t.ci, t.ci.mctx, t.ti.lctx); own := true
        let some (_, _, ci, mctx, lctx) := best | return fail 0 "no place"
        let r ← ({ ci with mctx }.runMetaM lctx (do
          let mut out := #[]
          for d in lctx do
            if d.isImplementationDetail || d.isAuxDecl then continue
            let k := match d.binderInfo with | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
            let p ← try Meta.isProp d.type catch _ => pure false
            out := out.push (Json.arr #[d.userName.eraseMacroScopes.toString, toJson (k : Nat), p])
          return Json.arr out)).toBaseIO
        match r with
        | .ok j => return Json.mkObj [("ok", true), ("vars", j)]
        | .error _ => return fail 0 "error"
    | "paths" =>            -- the projections that lead to the names of a pattern
      let r := (← recs.get).getD (nat "i") {}
      let p := (j.getObjVal? "pat").toOption.getD Json.null
      bgStop (nat "id") (nat "ms") fun tk _ => do
        let x ← match r.steps[nat "s" - 1]? with
          | some s => if nat "s" == 0 then pathsTerm tk r (nat "a") (nat "b") (nat "ty" == 1) p else pathsIntro tk s (nat "k") p
          | none => pathsTerm tk r (nat "a") (nat "b") (nat "ty" == 1) p
        match x with
        | .ok j => return Json.mkObj [("ok", true), ("tree", j)]
        | .error e => return fail 0 e
    | "sig" =>
      let some c := f.cmds[nat "i"]? | say (Json.mkObj [("id", nat "id"), ("ok", false)]); continue
      bg (nat "id") do
        let mut out := #[]
        for k in c.consts do out := out.push (Json.mkObj [("name", k.name.toString), ("args", ← argsOf c.after.env k.type)])
        return Json.mkObj [("ok", true), ("sigs", Json.arr out)]
    | "occ" =>              -- the arguments of constants in the finished proofs of a command
      let some c := f.cmds[nat "i"]? | say (Json.mkObj [("id", nat "id"), ("ok", false)]); continue
      let ns := (j.getObjValAs? (Array String) "names").toOption.getD #[]
      bgStop (nat "id") (nat "ms") fun tk _ => do
        let scope := c.before.scopes.head!
        let mut out := #[]
        for n in ns do
          let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 200000000, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls, cancelTk? := some tk }
          let r ← ((occurrences n.toName c.consts).run' {} {}).toIO ctx { env := c.after.env } |>.toBaseIO
          match r with
          | .ok (a, _) => out := out.push (Json.arr a)
          | .error e => out := out.push (Json.str (toString e))
        return Json.mkObj [("ok", true), ("occ", Json.arr out)]
    | "forget" =>
      let i := nat "i"
      bases.modify (·.erase i); recs.modify (·.erase i); keys.modify (·.filter fun k _ => k.1 != i)
    | "local" =>
      let i := nat "i"
      let r := (← recs.get).getD i {}
      let s? := r.steps[nat "s"]?
      let e? := r.steps[nat "e"]?
      let whole := nat "close" == 1
      bgStop (nat "id") (nat "ms") fun tk _ => do
        let some s := s? | return fail 0 "no step"
        if whole then localCheck tk s e? none text (nat "hb") else
          let some e := e? | return fail 0 "no step"
          let k ← match (← keys.get)[(i, nat "e")]? with
            | some k => pure (Except.ok k)
            | none =>
              let k ← within tk e.ci e.ti.mctxAfter {} 1000000 (do
                let mut gs := []
                for g in e.ti.goalsAfter do
                  unless ← g.isAssigned <||> g.isDelayedAssigned do gs := gs ++ [g]
                goalKeys gs)
              if let .ok k := k then keys.modify (·.insert (i, nat "e") k)
              pure k
          match k with
          | .ok k => localCheck tk s (some e) (some k) text (nat "hb")
          | .error e => return fail 0 e
    | "pairs" =>
      let r := (← recs.get).getD (nat "i") {}
      let l (k : String) := (j.getObjValAs? (Array String) k).toOption.getD #[]
      bgStop (nat "id") (nat "ms") fun tk _ => do
        let some s := r.steps[nat "s"]? | return fail 0 "no step"
        pairs tk s (l "openers") (l "closers") (nat "hb1") (nat "hb2") (nat "budget") (nat "cases" == 1)
    | "tclose" =>
      let t? := ((← recs.get).getD (nat "i") {}).terms[nat "t"]?
      bgStop (nat "id") (nat "ms") fun tk _ => do
        let some t := t? | return fail 0 "no term"
        termClose tk t text (nat "hb")
    | "search" =>
      let r := (← recs.get).getD (nat "i") {}
      let some c := f.cmds[nat "i"]? | say (Json.mkObj [("id", nat "id"), ("ok", false)]); continue
      bgStop (nat "id") (nat "ms") fun tk _ => do
        if nat "term" == 1 then
          let some t := r.terms[nat "s"]? | return fail 0 "no term"
          searchTerm tk c.before.env t (nat "hb")
        else
          let some s := r.steps[nat "s"]? | return fail 0 "no step"
          searchStep tk c.before.env s (nat "hb")
    | "try" =>
      let i := nat "i"
      let some c := f.cmds[i]? | continue
      let b := (← bases.get)[i]?
      bgStop (nat "id") (nat "ms") fun _ onStart =>
        checkText c.before text b (nat "hb") c.consts c.proofs true (nat "sorry" == 1) (some c.after.env) onStart (nat "quiet" == 1)
    | "seg" =>
      let i := nat "i"
      let l := nat "j"
      let some c := f.cmds[i]? | continue
      let part := f.cmds.extract i (l + 1)
      let cs := part.foldl (fun a c => a ++ c.consts) #[]
      let ps := part.foldl (fun a c => c.proofs.foldl (·.insert ·) a) ({} : NameSet)
      discard <| IO.asTask (prio := .dedicated) do
        let r ← try checkText c.before text none (nat "hb") cs ps
          catch e => pure <| Json.mkObj [("ok", false), ("err", toJson #[toString e])]
        say (r.setObjVal! "id" (nat "id"))
    | _ => say <| Json.mkObj [("op", "unknown")]
