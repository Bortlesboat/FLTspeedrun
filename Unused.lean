import Lean
open Lean
/-! For every theorem and definition of the project: the parameters that neither the rest of the statement nor the value mentions. -/
partial def go (ty v : Expr) (i : Nat) (out : Array Json) (own : Bool) : Array Json :=
  match ty.consumeMData, v.consumeMData with
  | .forallE n d b bi, .lam _ _ w _ =>
    let un := !b.hasLooseBVar 0 && !w.hasLooseBVar 0
    let k := match bi with | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
    let hd := match d.getForallBody.getAppFn with | .const c _ => c.toString | .sort _ => "Sort" | _ => ""
    let out := if un then out.push (Json.arr #[i, n.eraseMacroScopes.toString, (k : Nat), hd]) else out
    go b w (i + 1) out own
  | _, _ => out
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := args.head!.toName }] {} (trustLevel := 1024)
  for (m, k) in env.header.moduleNames.toList.zipIdx do
    let r := m.getRoot
    unless r == `OAI || r == `FLT do continue
    for c in env.header.moduleData[k]!.constants do
      let some v := c.value? (allowOpaque := true) | continue
      let out := go c.type v 0 #[] true
      if out.size > 0 && !c.name.isInternalDetail then
        IO.println (Json.mkObj [("m", m.toString), ("n", c.name.toString), ("thm", c matches .thmInfo _), ("un", Json.arr out)]).compress
