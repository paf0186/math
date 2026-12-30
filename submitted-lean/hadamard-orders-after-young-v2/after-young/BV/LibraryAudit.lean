module

import Lean
import all Lean.Util.CollectAxioms

open Lean

/- Use one dependency cache for all project proofs, including private lemmas. -/
run_cmd do
  let env ← importModules #[{ module := `Young }, { module := `WithBV }] {}
    (level := .private) (loadExts := false)
  let mut modules : Nat := 0
  let mut proofs : Array Name := #[]
  let header := env.header
  for m in header.moduleNames, data in header.moduleData do
    if [`Young, `WithBV, `ButsonTowers].any (·.isPrefixOf m) then
      modules := modules + 1
      for c in data.constants do
        if c.isAxiom then throwError "Unexpected axiom {c.name} in {m}"
        if c.isTheorem then proofs := proofs.push c.name
  if proofs.isEmpty then throwError "No theorems checked"
  let results := CollectAxioms.runM env (proofs.mapM CollectAxioms.collectAndGet)
  unless results.size == proofs.size do throwError "Missing axiom results"
  for name in proofs, result in results do
    unless result.unresolved.isEmpty do
      throwError "Missing proofs for {name}: {result.unresolved}"
    for a in result.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{name} depends on {a}"
  logInfo m!"Checked {proofs.size} theorems in {modules} project modules."
