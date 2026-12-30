import Young.TupleCounts
import Young.TwinAssembly

open Filter Finset ButsonTowers.ShortIntervalLengths
namespace Young.Headlines
open Results Tuples
open scoped Classical

variable {κ n₀ : ℕ}

theorem four_doublings (smooth : ThreeLogSmooth κ n₀) (counts : FourTuples) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (oddOrders16 x).card :=
  Results.four_doublings fourConstruction (fourCounts smooth counts)

theorem six_doublings (smooth : ThreeLogSmooth κ n₀) (counts : AlmostTuples) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card:ℝ) ≤ ε*x :=
  Results.six_doublings (almostCounts smooth counts)

theorem prime_targets_of_shiftedTuples (smooth : ThreeLogSmooth κ n₀) (counts : ShiftedTuples) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  Results.prime_targets (shiftedCounts smooth counts)

theorem primes_one_mod_64_of_shiftedTuples (smooth : ThreeLogSmooth κ n₀) (counts : ShiftedTuples)
    (pnt : ProgressionCount) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  Results.primes_one_mod_64 (shiftedCounts smooth counts) pnt

end Young.Headlines
