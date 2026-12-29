import TwoPair

/- Run after `lake build` with `lake env lean Audit.lean`. -/

open TwoPair

#print Hyp
#print HasHadamard
#check two_pair
#check cyclic
#check two_pair_iff

#print axioms two_pair
#print axioms cyclic
#print axioms two_pair_iff
#print axioms cert5
#print axioms cert7
#print axioms example_hyp
#print axioms example_strict

-- The strict example also supplies concrete witnesses for the two conclusions.
example : HasHadamard 220 ∧ HasHadamard 308 := cyclic example_hyp

-- The product hypotheses and the unconditional recursion.
#print CommonCut
#print Sparse.Encoded
#print Sparse.Split
#print Sparse.Flat
#check product_order
#check no_inherited_pair
#check recenter_iff
#check Five.iff_balanced
#check Sparse.Flat.mul
#check Sparse.extend_paired
#check Sparse.paired_fourth
#check Sparse.fourth_two_cuts
#check Sparse.fourth_two_powers
#check two_pair_border
#check bordered_product
#check multiplier_matched
#check Nineteen.no_common
#check Bin.mod8_iff
#check Bin.Bezout.iff
#check Bin.Family.mod16_iff
#check Bin.Family.interpolate

#print axioms goethals_seidel
#print axioms product_order
#print axioms compose_total
#print axioms no_inherited_pair
#print axioms recenter_iff
#print axioms Recovery.recovered
#print axioms Five.iff_balanced
#print axioms Five.of_symmetric
#print axioms Five.multiply
#print axioms Sparse.Split.paired
#print axioms Sparse.Flat.mul
#print axioms Sparse.extend_paired
#print axioms Sparse.five_not_flat
#print axioms Directions.flat_prime
#print axioms Sparse.paired_fourth
#print axioms Sparse.fourth_two_cuts
#print axioms Sparse.fourth_two_powers
#print axioms Base.BS.paired
#print axioms strict_power_input
#print axioms two_pair_border
#print axioms bordered_gs
#print axioms bordered_product
#print axioms BorderExample.test_even
#print axioms BorderExample.test_odd
#print axioms multiplier_matched
#print axioms Nineteen.no_common
#print axioms Nineteen.exists_paired
#print axioms Nineteen.no_triple
#print axioms Bin.mod8_iff
#print axioms Bin.reconstruct
#print axioms Bin.build_mod8
#print axioms Bin.necessary
#print axioms Bin.Bezout.iff
#print axioms Bin.cubic_inverse
#print axioms Bin.Inverse.iff
#print axioms Bin.Family.exact_iff
#print axioms Bin.Family.mod16_iff
#print axioms Bin.Family.mod32_shift
#print axioms Bin.Family.direction
#print axioms Bin.Family.diag_unique
#print axioms Bin.Family.williamson
#print axioms Bin.Family.repeated_repair
#print axioms Bin.Family.silent
#print axioms Bin.Family.interpolate
#print axioms Bin.Family.read_bil

-- The same orders by the even border. Also check a recovered product as a factor.
example : HasHadamard 220 ∧ HasHadamard 308 := two_pair_border BorderExample.test_even
example : HasHadamard 180 := multiply_power Recovery.recovered 1

-- Recognizing additional orientations of the cut factor and separating masks
-- after independent translations of the four output words.
#print Reversible
#print Separated
#print Sparse.SeparatedInput
#check reversible_iff
#check Sparse.extend_no_common
#check Separated.no_triple
#check Sparse.resistant_with_power
#print axioms reversible_iff
#print axioms reversible_order
#print axioms Sparse.extend_four
#print axioms Sparse.extend_no_common
#print axioms Separated.no_triple
#print axioms agrees.axis
#print axioms Sparse.seed_split
#print axioms Sparse.seed_robust
#print axioms Sparse.seed_not_flat
#print axioms Sparse.Robust.mul
#print axioms Sparse.extend_separated
#print axioms Sparse.resistant_fourth
#print axioms Sparse.resistant_with_power
#print axioms Sparse.SeparatedInput.finish

-- The same quadruple certifies both coupled arrays at each length.
#check separated_arrays
#check infinite_family
#print axioms separated_arrays
#print axioms separated_orders
#print axioms infinite_family

-- Invariant words and the number of solutions lost when requiring a unit.
#print Bin.Spectrum.Candidates
#print Bin.Spectrum.Good
#print Bin.Spectrum.Neither
#check Bin.Spectrum.candidates_count
#check Bin.Spectrum.missed_count
#print axioms Bin.Spectrum.lin_iff
#print axioms Bin.Spectrum.labels_count
#print axioms Bin.Spectrum.missed_count
#print axioms Bin.Spectrum.candidates_count

#check Complementary.no_shared_of_constant
#check power_no_shared
#print axioms Complementary.no_shared_of_constant
#print axioms power_no_shared
