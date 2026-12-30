import WithBV
import WithBV.DyadicPNT

#print axioms Young.Analytic.bv
#print axioms Young.Analytic.progressionCount
#print axioms Young.Analytic.primes_one_mod_64
#print axioms Young.Analytic.dyadicRelative
#print axioms Young.Analytic.relativeCounts
#print axioms Young.Analytic.density
#print axioms Young.Analytic.density_three
#check Young.Analytic.density
#check Young.Analytic.density_three
#print axioms Young.Analytic.siegelWalfisz_li
#check Young.Analytic.siegelWalfisz_li
#print axioms Young.Analytic.young_density_final
#print axioms Young.Analytic.young_density_DS
#print axioms Young.Analytic.young_density_final2
#print axioms Young.Analytic.pntAP
#print axioms Young.Analytic.siegelWalfiszAP
#print axioms Young.Linear.linearForms
#print axioms Young.positiveDensity_six
#check Young.Analytic.young_density_final2
#check Young.positiveDensity_six
#print Young.PositiveDensity

open scoped Classical in
example : ∃ δ : ℝ, 0 < δ ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀,
    δ * x ≤ ((Finset.Icc 1 ⌊x⌋₊).filter fun m =>
      Odd m ∧ ∃ A : Matrix (Fin (64*m)) (Fin (64*m)) ℝ, A.IsHadamard).card ∧
    δ * x ≤ ((Finset.Icc 1 ⌊x⌋₊).filter fun n =>
      ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsHadamard).card :=
  Young.positiveDensity_six

#print axioms Young.Tuples.width_of_valid
#print axioms Young.PrimesReview.youngLemma51
#print axioms Young.PrimesReview.youngLemma52
#print axioms Young.PrimesReview.bvPi_of_bv
#print axioms Young.PrimesReview.shiftedCounts_closed
#print axioms Young.PrimesReview.prime_targets_closed
#print axioms Young.PrimesReview.primes_one_mod_64_closed
#print axioms Review.Almost.IntermediateWidth.almostTuples
#print axioms Review.Almost.IntermediateWidth.almostWidth
#print axioms Young.Headlines.six_doublings_of_intermediate
#print axioms Young.Headlines.prime_targets
#print axioms Young.Headlines.primes_one_mod_64
#check Young.Headlines.six_doublings_of_intermediate
#check Young.Headlines.prime_targets
#check Young.Headlines.primes_one_mod_64

#print axioms Young.PrimesReview.transfer
#print axioms Review.Almost.IntermediateWidth.rareFailures
#print axioms Review.Almost.IntermediateWidth.shiftedTuples
#print axioms Review.Almost.IntermediateWidth.six_doublings
#print axioms Review.Almost.IntermediateWidth.prime_targets
#print axioms Review.Almost.IntermediateWidth.primes_one_mod_64
#check Review.Almost.IntermediateWidth.shiftedTuples
#check Review.Almost.IntermediateWidth.prime_targets
#check Review.Almost.IntermediateWidth.primes_one_mod_64

#print axioms Review.Almost.auxiliary_count
#print axioms Young.PrimesReview.AlmostWidth.almostCounts
#print axioms Young.PrimesReview.AlmostWidth.six_doublings
#print axioms Young.PrimesReview.AlmostWidth.prime_targets
#print axioms Young.PrimesReview.AlmostWidth.primes_one_mod_64
#check Young.PrimesReview.AlmostWidth.six_doublings
#check Young.PrimesReview.AlmostWidth.prime_targets
#check Young.PrimesReview.AlmostWidth.primes_one_mod_64
