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
    | .str _ l => l.startsWith "eq_" || l == "congr_simp" || l.startsWith "hcongr_" || l.startsWith "match_" || l == "injEq" || l.startsWith "proof_"
    | _ => true

partial def kinds : Expr → List BinderInfo
  | .forallE _ _ b i => i :: kinds b
  | .mdata _ e => kinds e
  | _ => []

/-- the same statement with the same brackets; names of arguments may differ -/
def sameType (c d : ConstantInfo) : Bool :=
  let t := d.type.instantiateLevelParams d.levelParams (c.levelParams.map mkLevelParam)
  c.levelParams.length == d.levelParams.length && t == c.type && kinds t == kinds c.type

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
    nerr := nerr + (← report after.messages)
    st := { after with messages := {}, infoState := { enabled := false }, snapshotTasks := #[], traceState := {} }
    ps := ps'
  let t1 ← IO.monoMsNow
  let (data, _) ← readModuleData old
  let mut nch : Nat := 0
  for c in data.constants do
    if isNoise c.name then continue
    match st.env.find? c.name with
    | none => nch := nch + 1; say <| Json.mkObj [("op", "missing"), ("name", c.name.toString)]
    | some d =>
      unless sameType c d do
        nch := nch + 1
        say <| Json.mkObj [("op", "changed"), ("name", c.name.toString), ("old", ← argsOf st.env c.type), ("new", ← argsOf st.env d.type)]
  if nerr == 0 && out != "" then writeModule st.env out
  say <| Json.mkObj [("op", "done"), ("errors", toJson nerr), ("changed", toJson nch), ("ms", toJson (t1 - t0))]

end Cmp

unsafe def main (args : List String) : IO Unit := do
  let path :: mod :: old :: rest := args | throw <| IO.userError "usage: Cmp FILE MODULE OLD [NEW]"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  Cmp.run path mod.toName old (rest.headD "")
