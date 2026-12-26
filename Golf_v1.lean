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

def errorsOf (log : MessageLog) (max := 3) : IO (Array String) := do
  let mut out := #[]
  for m in log.toList do
    if m.severity == .error || (m.kind == `hasSorry) then
      if out.size < max then
        out := out.push s!"{m.pos.line}:{m.pos.column} {((← m.data.toString).take 400).toString}"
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

def sameConst (c d : ConstantInfo) (isProof : Bool) : Bool := Id.run do
  if c.levelParams.length != d.levelParams.length then return false
  let ls := c.levelParams.map mkLevelParam
  if !(d.type.instantiateLevelParams d.levelParams ls == c.type) then return false
  if isProof then return true
  match c, d with
  | .defnInfo x, .defnInfo y => return y.value.instantiateLevelParams y.levelParams ls == x.value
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
partial def runText (st : Command.State) (text : String) (old? : Option Base) :
    IO (Parser.InputContext × Language.Lean.CommandParsedSnapshot × Command.State × MessageLog) := do
  let ictx := Parser.mkInputContext text "cand"
  let t ← Language.Lean.processCommands ictx {} st (old?.map fun o => (o.ictx, o.snap))
  let first := t.get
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

def checkText (st : Command.State) (text : String) (old? : Option Base) (hb : Nat)
    (expected : Array ConstantInfo) (proofs : NameSet) (single := false) : IO Json := do
  let t0 ← IO.monoMsNow
  if single then
    if let some e := parseOne st text then
      return Json.mkObj [("ok", false), ("ms", (← IO.monoMsNow) - t0), ("parse", true), ("err", toJson #[e])]
  let (_, _, fin, log) ← runText (withHeartbeats st hb) text old?
  let errs ← errorsOf log
  let ms := (← IO.monoMsNow) - t0
  if errs.size > 0 then
    return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson errs)]
  for c in expected do
    match fin.env.find? c.name with
    | none => return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson #[s!"missing {c.name}"])]
    | some d =>
      unless sameConst c d (proofs.contains c.name) do
        return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson #[s!"changed {c.name}"])]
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

structure Ref where
  start : Nat
  stop : Nat
  const : Name

partial def treesOf (s : Language.Lean.CommandParsedSnapshot) (acc : Array InfoTree := #[]) : Array InfoTree :=
  let acc := match s.elabSnap.infoTreeSnap.get.infoTree? with
    | some t => acc.push t
    | none => acc
  match s.nextCmdSnap? with
  | some n => treesOf n.get acc
  | none => acc

def collect (ts : Array InfoTree) : Array Step × Array Ref := Id.run do
  let mut out : Array Step × Array Ref := (#[], #[])
  for t in ts do
    out := t.foldInfo (init := out) fun ci i (steps, refs) =>
      match i with
      | .ofTacticInfo ti =>
        match ti.stx.getHeadInfo with
        | .original .. => (steps.push { ci, ti }, refs)
        | _ => (steps, refs)
      | .ofTermInfo ti =>
        match ti.stx with
        | .ident (.original ..) .. =>
          match ti.expr.getAppFn with
          | .const n _ =>
            (steps, refs.push ⟨(ti.stx.getPos?.getD 0).byteIdx, (ti.stx.getTailPos?.getD 0).byteIdx, n⟩)
          | _ => (steps, refs)
        | _ => (steps, refs)
      | _ => (steps, refs)
  return out

def runTac (g : MVarId) (stx : Syntax) : MetaM (List MVarId) := do
  instantiateMVarDeclMVars g
  let go : TermElabM (List MVarId) := Term.withoutErrToSorry <| Term.withSynthesize do
    Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic stx) *> Tactic.pruneSolvedGoals)
  go.run' {} {}

/-- Run `x` on a copy of the first goal before the step. -/
def atStep {α} (s : Step) (hb : Nat) (x : MVarId → MetaM α) : IO (Except String α) := do
  let some g := s.ti.goalsBefore.head? | return .error "no goal"
  let ci := { s.ci with mctx := s.ti.mctxBefore }
  let act : MetaM α := do
    let h0 ← IO.getNumHeartbeats
    withTheReader Core.Context (fun c => { c with
        maxHeartbeats := hb * 1000, initHeartbeats := h0, maxRecDepth := 2000 }) do
      g.withContext do
        let g' ← Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType)
        x g'.mvarId!
  match ← (ci.runMetaM {} act).toBaseIO with
  | .ok a => return .ok a
  | .error e => return .error (toString e)

def ppE (e : Expr) : MetaM String := do
  let stx ← Meta.Tactic.TryThis.delabToRefinableSyntax e
  return (← PrettyPrinter.ppTerm stx).pretty 100000

def closes (s : Step) (code : String) (hb : Nat) : IO Json := do
  let t0 ← IO.monoMsNow
  let stx ← match Parser.runParserCategory s.ci.env `tactic ("(" ++ code ++ ")") "run" with
    | .ok stx => pure stx
    | .error e => return Json.mkObj [("ok", false), ("err", toJson #["parse " ++ e])]
  let r ← atStep s hb fun g => do
    let gs ← runTac g stx
    unless gs.isEmpty do throwError "goals left: {gs.length}"
    if (← getThe Core.State).messages.hasErrors then throwError "logged errors"
    let e ← instantiateMVars (mkMVar g)
    if e.hasSorry then throwError "sorry"
  let ms := (← IO.monoMsNow) - t0
  match r with
  | .ok _ => return Json.mkObj [("ok", true), ("ms", ms)]
  | .error e => return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson #[(e.take 200).toString])]

def searchLib (s : Step) (hb : Nat) : IO Json := do
  let t0 ← IO.monoMsNow
  let r ← atStep s hb fun g0 => do
    let mut out : Array String := #[]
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
      out := out ++ (← go g ("intro " ++ " ".intercalate (names.map toString) ++ "; exact "))
    else
      out := out ++ (← go g0 "exact ")
    return out
  let ms := (← IO.monoMsNow) - t0
  match r with
  | .ok a => return Json.mkObj [("ok", decide (a.size > 0)), ("ms", ms), ("terms", toJson a)]
  | .error e => return Json.mkObj [("ok", false), ("ms", ms), ("err", toJson #[(e.take 200).toString])]

/-- The proof that the steps `s … e` gave to the first goal before `s`, if it is small. -/
def proofTerm (s e : Step) (maxSize : Nat) : IO Json := do
  let some g := s.ti.goalsBefore.head? | return Json.mkObj [("ok", false)]
  let ci := { e.ci with mctx := e.ti.mctxAfter }
  let act : MetaM (Option String) := g.withContext do
    let p ← instantiateMVars (mkMVar g)
    if p.hasExprMVar || p.hasSorry then return none
    let p := p.headBeta
    if (← p.numObjs) > maxSize then return none
    return some (← ppE p)
  match ← (ci.runMetaM {} act).toBaseIO with
  | .ok (some t) => return Json.mkObj [("ok", true), ("term", t)]
  | .ok none => return Json.mkObj [("ok", false), ("err", toJson #["large"])]
  | .error e => return Json.mkObj [("ok", false), ("err", toJson #[((toString e).take 200).toString])]

def stepsJson (steps : Array Step) (refs : Array Ref) : Json := Id.run do
  let mut ids : Std.HashMap Name Nat := {}
  let mut out := #[]
  for s in steps do
    let mut a := #[]
    let mut b := #[]
    for g in s.ti.goalsBefore do
      unless ids.contains g.name do ids := ids.insert g.name ids.size
      a := a.push (toJson (ids.getD g.name 0))
    for g in s.ti.goalsAfter do
      unless ids.contains g.name do ids := ids.insert g.name ids.size
      b := b.push (toJson (ids.getD g.name 0))
    out := out.push <| Json.arr #[(s.ti.stx.getPos?.getD 0).byteIdx, (s.ti.stx.getTailPos?.getD 0).byteIdx,
      s.ti.stx.getKind.toString, Json.arr a, Json.arr b]
  return Json.mkObj [("op", "steps"), ("steps", Json.arr out),
    ("refs", Json.arr (refs.map fun r => Json.arr #[r.start, r.stop, r.const.toString]))]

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
  let steps ← IO.mkRef (#[] : Array Step)
  let bg (id : Nat) (x : IO Json) : IO Unit := do
    discard <| IO.asTask (prio := .dedicated) do
      let r ← try x catch e => pure <| Json.mkObj [("ok", false), ("err", toJson #[toString e])]
      say (r.setObjVal! "id" id)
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
    | "tree" =>
      let some c := f.cmds[nat "i"]? | continue
      say <| Json.mkObj [("op", "tree"), ("i", nat "i"), ("tree", treeJson c.stx)]
    | "base" =>
      let i := nat "i"
      let some c := f.cmds[i]? | continue
      let t0 ← IO.monoMsNow
      let h := nat "hb"
      let (ictx, snap, _, log) ← runText (withHeartbeats c.before h) text none
      let errs ← errorsOf log
      if errs.isEmpty || nat "force" == 1 then
        bases.modify fun m => (m.filter fun k _ => k == i).insert i { text, ictx, snap }
      say <| Json.mkObj [("op", "base"), ("i", i), ("ok", errs.isEmpty), ("err", toJson errs), ("ms", (← IO.monoMsNow) - t0)]
    | "steps" =>            -- goals and constants of the last base
      let some b := (← bases.get)[nat "i"]? | say (Json.mkObj [("op", "nobase")]); continue
      let (ss, rs) := collect (treesOf b.snap)
      steps.set ss
      say (stepsJson ss rs)
    | "run" =>
      let some s := (← steps.get)[nat "s"]? | continue
      bg (nat "id") (closes s text (nat "hb"))
    | "search" =>
      let some s := (← steps.get)[nat "s"]? | continue
      bg (nat "id") (searchLib s (nat "hb"))
    | "term" =>
      let some s := (← steps.get)[nat "s"]? | continue
      let some e := (← steps.get)[nat "e"]? | continue
      bg (nat "id") (proofTerm s e (nat "max"))
    | "try" =>
      let i := nat "i"
      let some c := f.cmds[i]? | continue
      let b := (← bases.get)[i]?
      discard <| IO.asTask (prio := .dedicated) do
        let r ← try checkText c.before text b (nat "hb") c.consts c.proofs true
          catch e => pure <| Json.mkObj [("ok", false), ("err", toJson #[toString e])]
        say (r.setObjVal! "id" (nat "id"))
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
