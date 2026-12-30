import ListRepair.Coverage
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace ListRepair

structure ErasureProblem where
  n : ℕ
  positive : 0 < n
  entries : Fin n → Fin n → Option Bool

def signEntry (b : Bool) : ℚ := if b then 1 else -1

def completionMatrix {n : ℕ} (H : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => signEntry (H i j)

def ErasureProblem.completes (P : ErasureProblem) (H : Fin P.n → Fin P.n → Bool) : Prop :=
  ButsonTowers.IsHadamard (completionMatrix H) ∧
    ∀ i j b, P.entries i j = some b → H i j = b

noncomputable def ErasureProblem.holes (P : ErasureProblem) : ℚ :=
  size (fun i j => P.entries i j = none)

def ErasureProblem.input (P : ErasureProblem) : List (Option Bool) :=
  (List.finRange P.n).flatMap fun i => (List.finRange P.n).map (P.entries i)

def ErasureProblem.output (P : ErasureProblem) (answer : List (Fin P.n → Fin P.n → Bool)) :
    List (Option Bool) :=
  answer.flatMap fun H =>
    none :: ((List.finRange P.n).flatMap fun i => (List.finRange P.n).map (fun j => some (H i j)))

abbrev ErasureSolver := (P : ErasureProblem) → List (Fin P.n → Fin P.n → Bool)

def ErasureSolver.correct (solve : ErasureSolver) (B : ℚ) : Prop :=
  ∀ P, P.holes ≤ B * P.n → ∀ H, H ∈ solve P ↔ P.completes H

/-- Hexagon 2612.04791, Proposition 5.6. The absolute coefficient and
exponent encode the polynomial factor of the deterministic running time. -/
def PrescribedErasureListing : Prop :=
  ∃ K d : ℕ, ∀ B : ℚ, 1 ≤ B →
    ∃ (solve : ErasureSolver) (machine : Turing.TM2ComputableAux (Option Bool) (Option Bool)),
      solve.correct B ∧ ∀ P : ErasureProblem, P.holes ≤ B * P.n →
        Nonempty (Turing.TM2OutputsInTime machine.tm (P.input.map machine.inputAlphabet.symm)
          (some ((P.output (solve P)).map machine.outputAlphabet.symm))
          (⌈(2 : ℝ) ^ (20 * (B : ℝ) ^ 2)⌉₊ * K * P.n ^ d))

/-- Hexagon 2612.04791, Theorem 5.5. A list of distinct completions
of a sign square with at most Bn holes has cardinality at most 2^(2B^2). -/
def PrescribedErasureListBound : Prop :=
  ∀ (P : ErasureProblem) (B : ℚ), 1 ≤ B → P.holes ≤ B * P.n →
    ∀ L : Finset (Fin P.n → Fin P.n → Bool),
      (∀ H ∈ L, P.completes H) → (L.card : ℝ) ≤ (2 : ℝ) ^ (2 * (B : ℝ) ^ 2)

end ListRepair
