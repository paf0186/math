import WithBV.AlmostAssembly
import WithBV.Review.Almost.Final
import WithBV.ModelInputs
import WithBV.Review.Published52
import WithBV.Headlines

open Filter Finset
open scoped Classical

namespace Review.Combined
open Almost Young Young.Results

theorem replace_of_lemma1 (l1 : Lemma1Almost) : Replace :=
  replace_of (qpair Sieve.youngLemma51Two) (holder1 Sieve.youngLemma52One)
    (fourth_of (forms18_of l1))

theorem width_of_estimates (l1 : Lemma1Almost) (mod : Model) : IntermediateWidth :=
  Almost.intermediateWidth (replace_of_lemma1 l1) mod

theorem almostTuples_of_estimates (l1 : Lemma1Almost) (mod : Model) : Tuples.AlmostTuples :=
  (width_of_estimates l1 mod).almostTuples

theorem shiftedTuples_of_estimates (l1 : Lemma1Almost) (mod : Model) : Tuples.ShiftedTuples :=
  (width_of_estimates l1 mod).shiftedTuples

theorem six_doublings_of_estimates (l1 : Lemma1Almost) (mod : Model) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card : ℝ) ≤ ε * x :=
  (width_of_estimates l1 mod).six_doublings

theorem prime_targets_of_estimates (l1 : Lemma1Almost) (mod : Model) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  (width_of_estimates l1 mod).prime_targets

theorem primes_one_mod_64_of_estimates (l1 : Lemma1Almost) (mod : Model) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  (width_of_estimates l1 mod).primes_one_mod_64

theorem model_of_short (sh : Short) : Model :=
  Almost.model_of sh siegelWalfiszAP thetaPNT

theorem width_of_short (l1 : Lemma1AlmostFromTwo) (sh : Short) : IntermediateWidth :=
  Almost.intermediateWidth
    (replace_of (qpair Sieve.youngLemma51Two) (holder1 Sieve.youngLemma52One)
      (fourth_of (forms18_of_fromTwo l1))) (model_of_short sh)

/-- The matrix width assertion of almost.tex Theorem 1. -/
theorem almostWidth_of_short (l1 : Lemma1AlmostFromTwo) (sh : Short) :
    PrimesReview.AlmostWidth :=
  (width_of_short l1 sh).almostWidth Six.threeLogSmooth150

theorem almostTuples_of_short (l1 : Lemma1AlmostFromTwo) (sh : Short) : Tuples.AlmostTuples :=
  (width_of_short l1 sh).almostTuples

theorem shiftedTuples_of_short (l1 : Lemma1AlmostFromTwo) (sh : Short) : Tuples.ShiftedTuples :=
  (width_of_short l1 sh).shiftedTuples

theorem six_doublings_of_short (l1 : Lemma1AlmostFromTwo) (sh : Short) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card : ℝ) ≤ ε * x :=
  (width_of_short l1 sh).six_doublings

theorem prime_targets_of_short (l1 : Lemma1AlmostFromTwo) (sh : Short) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  (width_of_short l1 sh).prime_targets

theorem primes_one_mod_64_of_short (l1 : Lemma1AlmostFromTwo) (sh : Short) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  (width_of_short l1 sh).primes_one_mod_64

end Review.Combined
