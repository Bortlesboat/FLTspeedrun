/- Offline helper (never part of a submission): which constants of the project does the final theorem use? -/
import Lean
open Lean

partial def names (e : Expr) (s : NameSet) : NameSet := e.getUsedConstants.foldl (·.insert ·) s

def ofConst (env : Environment) (c : ConstantInfo) : NameSet := Id.run do
  let mut s := names c.type {}
  if let some v := c.value? (allowOpaque := true) then s := names v s
  match c with
  | .inductInfo i => for x in i.ctors do s := s.insert x
  | .ctorInfo i => s := s.insert i.induct
  | .recInfo i => for x in i.all do s := s.insert x
  | _ => pure ()
  return s

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `FLT }] {} (trustLevel := 1024) (loadExts := false)
  let mods := env.header.moduleNames
  let mine (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => let m := mods[i.toNat]!; m == `FLT || (`FLT).isPrefixOf m || (`OAI).isPrefixOf m || m == `Endgame || m == `Height || m == `Factor
    | none => false
  let root := args.head!.toName
  let mut todo := #[root]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut users : Std.HashMap Name (Array Name) := {}
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    let some c := env.find? n | continue
    for d in ofConst env c do
      if mine d then
        users := users.insert d ((users.getD d #[]).push n)
        unless seen.contains d do seen := seen.insert d; todo := todo.push d
  let out ← IO.getStdout
  for (n, c) in env.constants.map₁.toList do
    if mine n then
      let m := mods[(env.getModuleIdxFor? n).get!.toNat]!
      let k := match c with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | _ => "other"
      let u := users.getD n #[]
      out.putStrLn <| (Json.mkObj [("n", toString n), ("m", toString m), ("k", k), ("r", seen.contains n), ("int", n.isInternalDetail), ("nu", u.size), ("u", toJson ((u.extract 0 4).map toString))]).compress
