import Young
import WithBV
import Lean.Util.CollectAxioms

open Lean

/- Check every theorem in the imported project modules, including private lemmas. -/
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut proofs : Nat := 0
  let header := env.header
  for m in header.moduleNames, data in header.moduleData do
    if [`Young, `WithBV, `ButsonTowers].any (·.isPrefixOf m) then
      modules := modules + 1
      for c in data.constants do
        if c.isAxiom then throwError "Unexpected axiom {c.name} in {m}"
        if c.isTheorem then
          proofs := proofs + 1
          for a in ← collectAxioms c.name do
            unless [`propext, `Classical.choice, `Quot.sound].contains a do
              throwError "{m} theorem {c.name} depends on {a}"
  if proofs == 0 then throwError "No theorems checked"
  logInfo m!"Checked {proofs} theorems in {modules} project modules."
