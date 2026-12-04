import LeanFin

/-!
# Axiom audit

Lists every theorem declared in the `LeanFin` library and the axioms it depends on. The audit
passes when every theorem depends only on Lean's three standard axioms: `propext`,
`Classical.choice` and `Quot.sound`. A theorem with an unfinished proof would show `sorryAx`.
Run from the project root with `lake env lean checks/AxiomAudit.lean`.
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    if name.isInternal then continue
    unless info matches .thmInfo _ do continue
    match env.getModuleIdxFor? name with
    | some idx =>
      let mod := env.header.moduleNames[idx.toNat]!
      if (`LeanFin).isPrefixOf mod then names := names.push name
    | none => pure ()
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  let mut bad : Nat := 0
  for name in sorted do
    let axs ← liftCoreM (collectAxioms name)
    let extra := axs.toList.filter (fun a => !allowed.contains a)
    if extra.isEmpty then
      logInfo m!"OK    {name}"
    else
      bad := bad + 1
      logInfo m!"FAIL  {name} depends on {extra}"
  logInfo m!"AXIOM AUDIT: {sorted.size} theorems checked, {bad} with axioms beyond the standard three"
  if bad > 0 then throwError "axiom audit failed"
