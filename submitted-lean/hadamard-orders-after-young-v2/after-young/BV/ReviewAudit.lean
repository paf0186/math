import WithBV.Four.RepCount
import WithBV.Review.Almost.MainTerm
import WithBV.AlmostResults
import WithBV.ModelInputs
import WithBV.FourReview
import WithBV.AlmostAssembly

#print axioms Review.Almost.almostTuples
#print axioms Review.Almost.almostTuples_of_lemma1
#print axioms Review.Combined.siegelWalfiszAP
#print axioms Review.Combined.intermediateWidth_of_lemma1
#print axioms Review.Combined.almostTuples_of_lemma1
#print axioms Review.Combined.six_doublings
#check Review.Combined.intermediateWidth_of_lemma1
#check Review.Combined.almostTuples_of_lemma1

#print axioms Young.Review.recipAP
#print axioms Young.Review.firstMoment
#print axioms Young.Review.fourTuples
#print axioms Young.Review.model_of_mass
#print axioms Young.Review.modelMass_of_class
#print axioms Young.Review.secondMoment_of_parts
#print axioms Young.Review.holderI1
#print axioms Young.Review.holderI2
#print axioms Young.Review.fourTuples_52
#print axioms Young.Review.four_doublings_52
#check Young.Review.fourTuples_52
#check Young.Review.four_doublings_52

#print axioms Young.Sieve.youngLemma51Two
#print axioms Young.Sieve.youngLemma51One
#print axioms Review.Combined.intermediateWidth
#print axioms Review.Combined.almostTuples
#print axioms Review.Combined.six_doublings_of_lemma1
#print axioms Young.Review.fourLarge
#print axioms Young.Review.four_doublings_published
#print axioms Young.Review.fourTuples_published
#print axioms Young.Review.four_doublings_of_published
#check Review.Combined.six_doublings_of_lemma1
#check Young.Review.four_doublings_of_published

#print axioms Young.Sieve2.arith_large_sieve
#print axioms Young.Review.LS.arithLargeSieve36
#print axioms Young.Review.fourLarge_unconditional
#print axioms Young.Review.fourTuples_of_class
#print axioms Young.Review.four_doublings_of_class
#check Young.Review.fourLarge_unconditional
#check Young.Review.four_doublings_of_class

#print axioms Young.Review.youngLemma52
#print axioms Young.Review.secondMoment
#print axioms Young.Review.fourTuples_of_estimates
#print axioms Young.Review.four_doublings_of_estimates
#check Young.Review.secondMoment
#check Young.Review.fourTuples_of_estimates
#check Young.Review.four_doublings_of_estimates

#print axioms Review.Combined.thetaPNT
#print axioms Review.Combined.harmonic_class
#print axioms Review.Almost.kernel_le_F
#print axioms Review.Almost.prod_lower
#print axioms Review.Almost.crt_count
#print axioms Young.Sieve.youngLemma52One
#print axioms Review.Combined.replace_of_lemma1
#print axioms Review.Combined.width_of_estimates
#print axioms Review.Combined.almostTuples_of_estimates
#print axioms Review.Combined.shiftedTuples_of_estimates
#print axioms Review.Combined.six_doublings_of_estimates
#print axioms Review.Combined.prime_targets_of_estimates
#print axioms Review.Combined.primes_one_mod_64_of_estimates
#check Review.Combined.almostTuples_of_estimates
#check Review.Combined.shiftedTuples_of_estimates
#check Review.Combined.six_doublings_of_estimates
#check Review.Combined.prime_targets_of_estimates
#check Review.Combined.primes_one_mod_64_of_estimates

#print axioms Review.Almost.main_value
#print axioms Young.Review.youngLemma51Two
#print axioms Young.Review.rep_identity
#print axioms Young.Review.N2_le_lemma51

#print axioms Review.Almost.Lemma1Almost.fromTwo
#print axioms Review.Almost.forms18_of_fromTwo
#print axioms Review.Almost.model_of
#print axioms Review.Almost.almostTuples_of_short
#print axioms Review.Almost.six_doublings_of_short
#print axioms Review.Combined.model_of_short
#print axioms Review.Combined.width_of_short
#print axioms Review.Combined.almostWidth_of_short
#print axioms Review.Combined.almostTuples_of_short
#print axioms Review.Combined.shiftedTuples_of_short
#print axioms Review.Combined.six_doublings_of_short
#print axioms Review.Combined.prime_targets_of_short
#print axioms Review.Combined.primes_one_mod_64_of_short
#check Review.Combined.model_of_short
#check Review.Combined.width_of_short
#check Review.Combined.almostTuples_of_short
#check Review.Combined.shiftedTuples_of_short
#check Review.Combined.six_doublings_of_short
#check Review.Combined.prime_targets_of_short
#check Review.Combined.primes_one_mod_64_of_short
#print axioms Young.Review.replace_of
#print axioms Young.Review.four_doublings_rep
#print axioms Young.Review.wA_relax
#print axioms Young.Review.replace_of_moments
#print axioms Young.Review.fourTuples_of_moments
#print axioms Young.Review.four_doublings_of_moments
#check Young.Review.replace_of_moments
#check Young.Review.fourTuples_of_moments
#check Young.Review.four_doublings_of_moments

#print axioms Young.Review.holderGcd
#print axioms Young.Review.four_doublings_rep2
#print axioms Young.Review.holderGcd_unconditional
#print axioms Young.Review.replace_of_fourthMoment
#print axioms Young.Review.fourTuples_of_fourthMoment
#print axioms Young.Review.four_doublings_of_fourthMoment
#check Young.Review.holderGcd_unconditional
#check Young.Review.fourTuples_of_fourthMoment
#check Young.Review.four_doublings_of_fourthMoment

section Statements
open Filter Finset
open scoped Classical

example (h4 : Young.Review.FourthMoment) (cm : Young.Review.ClassMass) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop,
      δ * x ≤ ((Icc 1 x).filter fun m =>
        Odd m ∧ ∃ A : Matrix (Fin (16*m)) (Fin (16*m)) ℝ, A.IsHadamard).card :=
  Young.Review.four_doublings_of_fourthMoment h4 cm

variable (l1 : Review.Almost.Lemma1AlmostFromTwo) (sh : Review.Almost.Short)
include l1 sh

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (((Icc X (2*X)).filter fun n => Odd n ∧
      ¬ ∃ b, Nonempty (Young.Rows (Fin (8*n*b)) (8*n) b) ∧ 8 ∣ b ∧ ¬16 ∣ b ∧
        (b : ℝ) ≤ 200 * Real.exp (Real.log X ^ (9/10 : ℝ)) ^ 2).card : ℝ) ≤ ε*X :=
  Review.Combined.almostWidth_of_short l1 sh

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    (((Icc 1 x).filter fun m =>
      Odd m ∧ ¬ ∃ A : Matrix (Fin (64*m)) (Fin (64*m)) ℝ, A.IsHadamard).card : ℝ) ≤ ε*x :=
  Review.Combined.six_doublings_of_short l1 sh

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    ((((Icc 1 x).filter Nat.Prime).filter fun p =>
      ¬ ∃ A : Matrix (Fin (4096*p)) (Fin (4096*p)) ℝ, A.IsHadamard).card : ℝ) ≤
        ε * (x / Real.log x) :=
  Review.Combined.prime_targets_of_short l1 sh

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    let P := ((Icc 1 x).filter Nat.Prime).filter fun p => 64 ∣ p-1
    ((P.filter fun p =>
      ¬ ∃ A : Matrix (Fin (4*p)) (Fin (4*p)) ℝ, A.IsHadamard).card : ℝ) ≤ ε * P.card :=
  Review.Combined.primes_one_mod_64_of_short l1 sh

end Statements
