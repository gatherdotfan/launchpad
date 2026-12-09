import Launchpad.Verify
import LaunchpadProofs.Graduate
import LaunchpadProofs.Admin
import LaunchpadProofs.Sweep
import LaunchpadProofs.Claim
import LaunchpadProofs.Buy
import LaunchpadProofs.Sell
import LaunchpadProofs.Swap
import LaunchpadProofs.Liquidity
import LaunchpadProofs.OpenPool
import LaunchpadProofs.InitConfig
import LaunchpadProofs.Buyback
import LaunchpadProofs.LaunchMain
import LaunchpadProofs.Witness

/-!
Every theorem in the `LaunchpadProofs` and `Launchpad` namespaces, found by walking the environment (not a
list kept by hand), with the axioms it rests on. The run fails unless each rests on `propext`,
`Classical.choice` and `Quot.sound` only. `scripts/audit.sh` runs it.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (name, ci) in env.constants.toList do
    if ((`LaunchpadProofs).isPrefixOf name || (`Launchpad).isPrefixOf name) then
      if let .thmInfo _ := ci then names := names.push name
  let mut bad : Array (Name × Name) := #[]
  for name in names do
    let axs ← liftCoreM (Lean.collectAxioms name)
    for a in axs do
      unless ok.contains a do bad := bad.push (name, a)
  if bad.isEmpty then
    logInfo m!"{names.size} theorems in LaunchpadProofs and Launchpad: standard axioms only"
  else
    for (n, a) in bad do logError m!"{n} also rests on {a}"
    throwError m!"{bad.size} non-standard dependencies among {names.size} theorems"
