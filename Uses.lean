/- Offline helper (never part of a submission): lists what the frozen tactics prove, read from the compiled proofs. -/
import Lean
open Lean Meta

def ratesFin : List Name := [`OAI.NumberTheory.Beal.Rate.Ladder.Fits.le, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.lt]
def ratesHint : List Name := [`OAI.NumberTheory.Beal.Rate.Ladder.Fits.below, `OAI.NumberTheory.Beal.Rate.Ladder.Fits.above]

def ppo (e : Expr) : MetaM String := do
  try return ((← ppExpr e).pretty 10000) catch _ => return "?"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := args.map String.toName
  let env ← importModules (mods.toArray.map fun m => { «module» := m, importAll := true }) {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000,
    options := (({} : Options).set `pp.maxSteps (20000 : Nat)).set `pp.proofs true }
  let act : MetaM Unit := do
    for m in mods do
      let some i := env.getModuleIdx? m | continue
      for n in env.header.moduleData[i.toNat]!.constNames do
        let some c := env.find? n | continue
        let some v := c.value? (allowOpaque := true) | continue
        let known := v.getUsedConstants
        unless known.any (fun k => ratesFin.contains k || (`OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore).isPrefixOf k) do continue
        forEachExpr' v fun e => do
          let f := e.getAppFn
          if let .const k _ := f then
            if ratesFin.contains k && e.getAppNumArgs == 8 then
              let a := e.getAppArgs
              let hs ← IO.mkRef (#[] : Array String)
              for z in [a[5]!, a[6]!] do
                forEachExpr' z fun y => do
                  if let .const q _ := y.getAppFn then
                    if ratesHint.contains q && y.getAppNumArgs == 6 then
                      let h := y.getAppArgs[5]!
                      let t ← ppo (← inferType h)
                      unless (← hs.get).contains t do hs.modify (·.push t)
                  return true
              IO.println s!"RATES {m} {n} {if k == ratesFin.head! then "≤" else "<"}\n   GOAL {← ppo a[1]!}  {if k == ratesFin.head! then "≤" else "<"}  {← ppo a[2]!}"
              for h in ← hs.get do IO.println s!"   HINT {h}"
              return false
          return true
  discard <| (act.run' {} {}).toIO ctx { env }
