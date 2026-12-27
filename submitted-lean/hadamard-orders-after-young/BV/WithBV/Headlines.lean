import Young.Three.Top
import WithBV.ShiftedTuples
import WithBV.PrimesClosed
import WithBV.Intermediate

open Filter Finset ButsonTowers.ShortIntervalLengths
open scoped Classical

namespace Young.Headlines
open Results
open _root_.Review.Almost

variable {κ n₀ : ℕ}

theorem six_doublings_of_intermediate (smooth : ThreeLogSmooth κ n₀)
    (iw : IntermediateWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card:ℝ) ≤ ε*x :=
  six_doublings smooth iw.almostTuples

theorem prime_targets (smooth : ThreeLogSmooth κ n₀) (iw : IntermediateWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  PrimesReview.prime_targets_closed smooth (iw.almostWidth smooth)

theorem primes_one_mod_64 (smooth : ThreeLogSmooth κ n₀) (iw : IntermediateWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  PrimesReview.primes_one_mod_64_closed smooth (iw.almostWidth smooth)

end Young.Headlines

namespace Review.Almost.IntermediateWidth
open Young Young.Results

theorem six_doublings (iw : IntermediateWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card:ℝ) ≤ ε*x :=
  Headlines.six_doublings Six.threeLogSmooth150 iw.almostTuples

theorem prime_targets (iw : IntermediateWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  Headlines.prime_targets_of_shiftedTuples Six.threeLogSmooth150 iw.shiftedTuples

theorem primes_one_mod_64 (iw : IntermediateWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  Headlines.primes_one_mod_64_of_shiftedTuples Six.threeLogSmooth150 iw.shiftedTuples
    Analytic.progressionCount

end Review.Almost.IntermediateWidth

namespace Young.PrimesReview.AlmostWidth
open Young.Results

theorem six_doublings (aw : AlmostWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card : ℝ) ≤ ε*x :=
  Results.six_doublings (aw.almostCounts Six.threeLogSmooth150)

theorem prime_targets (aw : AlmostWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card : ℝ) ≤ ε*(x/Real.log x) :=
  prime_targets_closed Six.threeLogSmooth150 aw

theorem primes_one_mod_64 (aw : AlmostWidth) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card : ℝ) ≤ ε*(progression x).card :=
  primes_one_mod_64_closed Six.threeLogSmooth150 aw

end Young.PrimesReview.AlmostWidth
