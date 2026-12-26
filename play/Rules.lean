import FLT
open Lean
def goExpr (tgt : Name) (cnt : IO.Ref (NameMap Nat)) (tot : IO.Ref Nat) (e : Expr) : IO Unit := do
  let seen ← IO.mkRef ({} : Std.HashSet UInt64)
  let rec visit (e : Expr) (fuel : Nat) : IO Unit := do
    match fuel with
    | 0 => pure ()
    | fuel+1 =>
      if (← seen.get).contains e.hash then return
      seen.modify (·.insert e.hash)
      if e.isApp && e.getAppFn.isConstOf tgt then
        tot.modify (·+1)
        let mut s : NameSet := {}
        for a in e.getAppArgs do
          for c in a.getUsedConstants do s := s.insert c
        for c in s do cnt.modify fun m => m.insert c ((m.find? c).getD 0 + 1)
      match e with
      | .app f a => visit f fuel; visit a fuel
      | .lam _ t b _ => visit t fuel; visit b fuel
      | .forallE _ t b _ => visit t fuel; visit b fuel
      | .letE _ t v b _ => visit t fuel; visit v fuel; visit b fuel
      | .mdata _ b => visit b fuel
      | .proj _ _ b => visit b fuel
      | _ => pure ()
  visit e 100000
run_cmd
  let env ← getEnv
  for tgt in [`By.rates, `By.bound, `By.bounds] do
    let cnt ← IO.mkRef ({} : NameMap Nat); let tot ← IO.mkRef 0
    for (n, c) in env.constants.map₁.toList do
      let some i := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[i]!
      unless m.getRoot == `OAI || m.getRoot == `FLT do continue
      if let some v := c.value? (allowOpaque := true) then
        if (v.find? (·.isConstOf tgt)).isSome then goExpr tgt cnt tot v
    IO.println s!"== {tgt} {← tot.get}"
    for (ky, nu) in (← cnt.get).toList do
      if (ky.toString.splitOn "Rate.").length > 1 || (ky.toString.splitOn "Scale.").length > 1 || (`And).isPrefixOf ky || ky.toString.startsWith "le_" || ky.toString.startsWith "Eq" || ky.toString.startsWith "max" || ky.toString.startsWith "pow" || ky.toString.startsWith "Nat.succ" || ky.toString.startsWith "LE" || ky.toString.startsWith "Mathlib.Meta" || ky.toString.startsWith "Nat.lt" then IO.println s!"{nu} {ky}"
