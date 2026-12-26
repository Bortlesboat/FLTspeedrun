/- Offline helper (never part of a submission): `Cmp FILE MODULE OLD.olean` elaborates FILE as MODULE and
prints one JSON object per line: every error, and every constant of the old compiled module that is
missing or has another statement now. -/
import Lean
open Lean Elab

namespace Cmp

def baseOpts : Options :=
  let o : Options := {}
  let o := o.setBool `autoImplicit false
  let o := o.setBool `Elab.async false
  let o := o.setBool `internal.cmdlineSnapshots false
  let o := o.setBool `linter.all false
  o

def argsJson (ty : Expr) : MetaM Json := Meta.forallTelescope ty fun xs r => do
  let mut out := #[]
  let pp (e : Expr) : MetaM String := try pure (toString (← PrettyPrinter.ppExpr e)) catch _ => pure "?"
  for x in xs do
    let d ← x.fvarId!.getDecl
    let k := match d.binderInfo with | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
    out := out.push (Json.arr #[d.userName.eraseMacroScopes.toString, toJson (k : Nat), ← pp d.type])
  out := out.push (Json.arr #["", toJson (9 : Nat), ← pp r])
  return Json.arr out

def argsOf (env : Environment) (ty : Expr) : IO Json := do
  let opts : Options := (({} : Options).set `pp.maxSteps (600 : Nat)).set `format.width (1000000 : Nat)
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 100000000, options := opts }
  let act : CoreM Json := (argsJson ty).run' {} {}
  let r ← (act.toIO ctx { env }).toBaseIO
  return match r with
    | .ok (j, _) => j
    | .error _ => Json.null

def isNoise (n : Name) : Bool :=
  n.isInternalDetail || n.hasMacroScopes || match n with
    | .str _ l => l.startsWith "eq_" || l == "congr_simp" || l.startsWith "hcongr_" || l.startsWith "match_" || l == "injEq" || l.startsWith "proof_" ||
      [ "sizeOf_spec", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "below", "brecOn", "ctorElim", "ctorElimType"].contains l || (l == "inj" && n.getPrefix matches .str _ "mk")
    | _ => true

structure Tele where
  infos : Array BinderInfo := #[]
  types : Array Expr := #[]        -- as they are, with loose variables for the earlier arguments
  concl : Expr := .sort .zero

partial def tele (e : Expr) (t : Tele := {}) : Tele :=
  match e with
  | .forallE _ d b i => tele b { t with infos := t.infos.push i, types := t.types.push d }
  | .mdata _ e => tele e t
  | e => { t with concl := e }

def freeVar (i : Nat) : Expr := .fvar ⟨.num `arg i⟩

/-- Match the arguments of `n` from number `j` on with unused arguments of `o`: explicit ones in order,
the others in any order.  `m` holds what the earlier ones were matched with. -/
partial def matchArgs (o n : Tele) (oty : Array Expr) (oc : Expr) (j : Nat) (m : Array Expr) (used : Array Bool) :
    StateM Nat (Bool × Array Expr) := do
  if (← get) == 0 then return (false, m)
  modify (· - 1)
  if j == n.types.size then return (n.concl.instantiateRev m == oc, m)
  let ty := (n.types[j]!).instantiateRev m
  let k := n.infos[j]!
  for i in [0:o.types.size] do
    if used[i]! || o.infos[i]! != k then continue
    if oty[i]! == ty then
      let r ← matchArgs o n oty oc (j + 1) (m.push (freeVar i)) (used.set! i true)
      if r.1 then return r
    if k == .default then return (false, m)
  return (false, m)

partial def perms (l : List Name) : List (List Name) :=
  if l.isEmpty then [[]] else l.flatMap fun x => (perms (l.erase x)).map (x :: ·)

/-- for a constant whose arguments come in another order now: new position ↦ old position, and the same for universes -/
abbrev Perms := Std.HashMap Name (Array Nat × List Nat)

partial def normal (p : Perms) (e : Expr) : Expr :=
  match e with
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args := e.getAppArgs.map (normal p)
    match f with
    | .const n us =>
      match p[n]? with
      | some (q, ul) =>
        let us' := ul.map fun i => us.getD i .zero
        if args.size < q.size then mkAppN f args else
        let old := (List.range q.size).toArray.map fun i => args[(q.idxOf? i).getD 0]!
        mkAppN (.const n us') (old ++ args.extract q.size args.size)
      | none => mkAppN f args
    | _ => mkAppN (normal p f) args
  | .lam n t b i => .lam n (normal p t) (normal p b) i
  | .forallE n t b i => .forallE n (normal p t) (normal p b) i
  | .letE n t v b i => .letE n (normal p t) (normal p v) (normal p b) i
  | .mdata _ b => normal p b
  | .proj n i b => .proj n i (normal p b)
  | e => e

def freeIdx : Expr → Nat
  | .fvar ⟨.num _ i⟩ => i
  | _ => 0

/-- universe levels in normal form: `max 1 (u+1)` and `u+1` are the same -/
def levels (e : Expr) : Expr := e.replaceLevel fun l => some l.normalize

/-- the same statement, where implicit arguments may come in another order and names may differ -/
def sameType (ps : Perms) (c d : ConstantInfo) : Bool × Perms := Id.run do
  if c.levelParams.length != d.levelParams.length then return (false, ps)
  let ct := levels (normal {} c.type)
  let o := tele ct
  let ot := o.types.size
  let vars := (Array.range ot).map freeVar
  let oty := o.types.mapIdx fun i t => t.instantiateRev (vars.extract 0 i)
  let oc := o.concl.instantiateRev vars
  let dt := levels (normal ps d.type)
  for ls in (c.levelParams :: (if c.levelParams.length ≤ 4 then perms c.levelParams else [])) do
    let t := dt.instantiateLevelParams d.levelParams (ls.map mkLevelParam)
    let ul := c.levelParams.map fun n => (ls.idxOf? n).getD 0
    let n := tele t
    if n.types.size != ot then return (false, ps)
    if t == ct && n.infos == o.infos then
      return (true, if ls == c.levelParams then ps else ps.insert c.name (#[], ul))
    let ((r, m), _) := (matchArgs o n oty oc 0 #[] (Array.replicate ot false)).run 3000
    if r then
      let mut q := m.map freeIdx                -- without the end that stays in place, for partial applications
      while q.size > 0 && q[q.size - 1]! == q.size - 1 do q := q.pop
      return (true, ps.insert c.name (q, ul))
  return (false, ps)

/-- for a failed match: the first argument of the new statement that fits nothing (greedy), or the conclusions -/
def whyNot (ps : Perms) (c d : ConstantInfo) : String := Id.run do
  let o := tele (normal {} c.type)
  let vars := (Array.range o.types.size).map freeVar
  let oty := o.types.mapIdx fun i t => t.instantiateRev (vars.extract 0 i)
  let oc := o.concl.instantiateRev vars
  let n := tele ((normal ps d.type).instantiateLevelParams d.levelParams (c.levelParams.map mkLevelParam))
  let mut m : Array Expr := #[]
  let mut used := Array.replicate o.types.size false
  for j in [0:n.types.size] do
    let ty := (n.types[j]!).instantiateRev m
    let mut hit := false
    for i in [0:o.types.size] do
      if !hit && !used[i]! && o.infos[i]! == n.infos[j]! && oty[i]! == ty then
        hit := true; used := used.set! i true; m := m.push (freeVar i)
    unless hit do
      let left := (List.range o.types.size).filter (fun i => !used[i]!) |>.map fun i => s!"{oty[i]!}"
      return s!"arg {j} {ty} || LEFT {left}"
  return s!"concl {n.concl.instantiateRev m} || {oc}"

/-- constants of a file sorted so that each comes after the ones its type mentions -/
partial def ordered (cs : Array ConstantInfo) : IO (Array ConstantInfo) := do
  let all : Std.HashMap Name ConstantInfo := cs.foldl (fun m c => m.insert c.name c) {}
  let seen ← IO.mkRef ({} : NameSet)
  let out ← IO.mkRef (#[] : Array ConstantInfo)
  let rec go (c : ConstantInfo) : IO Unit := do
    if (← seen.get).contains c.name then return
    seen.modify (·.insert c.name)
    for n in c.type.getUsedConstants do
      if let some d := all[n]? then go d
    out.modify (·.push c)
  for c in cs do go c
  out.get

partial def run (path : String) (mod : Name) (old : System.FilePath) (out : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let say (j : Json) : IO Unit := do IO.println j.compress; (← IO.getStdout).flush
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input path
  let (header, ps, msgs) ← Parser.parseHeader ictx
  let (env, msgs) ← processHeader header baseOpts msgs ictx (trustLevel := 1024) (leakEnv := true) (mainModule := mod)
  let mut nerr : Nat := 0
  let report (log : MessageLog) : IO Nat := do
    let mut k := 0
    for m in log.toList do
      if m.severity == .error || m.kind == `hasSorry then
        k := k + 1
        say <| Json.mkObj [("op", "error"), ("line", m.pos.line), ("col", m.pos.column), ("msg", ((← m.data.toString).take 600).toString)]
    return k
  nerr := nerr + (← report msgs)
  let mut st := Command.mkState env {} baseOpts
  let mut ps := ps
  let mut slow : Array (Nat × Nat) := #[]
  repeat
    let scope := st.scopes.head!
    let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (stx, ps', log) := Parser.parseCommand ictx pmctx ps {}
    if Parser.isTerminalCommand stx then
      nerr := nerr + (← report log)
      break
    let ctx : Command.Context := { cmdPos := ps.pos, fileName := path, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
    let r ← (((Command.withLoggingExceptions (Command.elabCommandTopLevel stx)) ctx).run { st with messages := log }).toBaseIO
    let after ← match r with
      | .ok (_, s) => pure s
      | .error _ => throw <| IO.userError "elaborator failed"
    nerr := nerr + (← report log) + (← report after.messages)      -- Lean drops the syntax errors in `log` when it elaborates
    st := { after with messages := {}, infoState := { enabled := false }, snapshotTasks := #[], traceState := {} }
    ps := ps'
  let t1 ← IO.monoMsNow
  let (data, _) ← readModuleData old
  let mut nch : Nat := 0
  let mut pm : Perms := {}
  -- in the order of the file, so that what a statement mentions has been compared before it
  for c in ← ordered data.constants do
    let noise := isNoise c.name
    match st.env.find? c.name with
    | none =>
      unless noise do
        nch := nch + 1
        say <| Json.mkObj [("op", "missing"), ("name", c.name.toString)]
    | some d =>
      let (same, pm') := sameType pm c d
      if same && !noise then
        if let some (q, _) := pm'[c.name]? then
          if q.size > 0 then
            say <| Json.mkObj [("op", "perm"), ("name", c.name.toString)]
            -- an implicit or instance argument on the other side of an explicit one: matters only where the constant is used without arguments
            let inf := (tele d.type).infos
            let mut cross := false
            for j in [0:q.size] do
              for k in [0:q.size] do
                if inf[j]! == .default && inf[k]! != .default && (decide (k < j)) != (decide (q[k]! < q[j]!)) then cross := true
            if cross then say <| Json.mkObj [("op", "order"), ("name", c.name.toString)]
      pm := pm'
      unless same || noise do
        nch := nch + 1
        say <| Json.mkObj [("op", "changed"), ("name", c.name.toString), ("old", ← argsOf st.env c.type), ("new", ← argsOf st.env d.type), ("why", ((whyNot pm c d).take 1500).toString)]
  if nerr == 0 && out != "" then writeModule st.env out
  say <| Json.mkObj [("op", "done"), ("errors", toJson nerr), ("changed", toJson nch), ("ms", toJson (t1 - t0))]

end Cmp

unsafe def main (args : List String) : IO Unit := do
  let path :: mod :: old :: rest := args | throw <| IO.userError "usage: Cmp FILE MODULE OLD [NEW]"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Cmp.run path mod.toName old (rest.headD "")
