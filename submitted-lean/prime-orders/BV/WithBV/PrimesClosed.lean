/- Source: claude-review-primes, PrimesClosed.lean. -/
import WithBV.PrimesMain
import WithBV.PrimesBVBridge
import WithBV.DyadicPNT

/-!
# The prime-target results with B-V and Siegel-Walfisz discharged

`Young.Analytic.bv` and `Young.Analytic.siegelWalfisz_li` are
claude-lean-analytic's proofs from kimihiro64/bombieri-vinogradov (built
against the same Lean and Mathlib). WithBV.Headlines applies the proved
smoothness estimate, leaving only `AlmostWidth` (almost.tex Theorem 1).
-/

open Young.Results ButsonTowers.ShortIntervalLengths
open scoped Classical
namespace Young.PrimesReview

theorem shiftedCounts_closed {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (width : AlmostWidth) : ShiftedCounts :=
  shiftedCounts_of_inputs smooth Young.Analytic.siegelWalfisz_li
    (bvPi_of_bv Young.Analytic.bv) width

theorem prime_targets_closed {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (width : AlmostWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  prime_targets (shiftedCounts_closed smooth width)

theorem primes_one_mod_64_closed {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (width : AlmostWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  primes_one_mod_64 (shiftedCounts_closed smooth width) Young.Analytic.progressionCount

end Young.PrimesReview
