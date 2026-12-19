import TwoPair

/- Run with `lake env lean Audit.lean` after `lake build`. -/

open TwoPair

#print Hyp
#print HasHadamard
#print DefectPaired
#print Shared
#print Nineteen.Invariant

#check two_pair
#check cyclic
#check two_pair_iff
#check two_pair_border
#check example_hyp
#check example_strict
#check multiplier_matched
#check Nineteen.exists_paired
#check Nineteen.no_common
#check Nineteen.no_triple
#check Complementary.no_shared_of_constant
#check power_no_shared

#print axioms two_pair
#print axioms cyclic
#print axioms two_pair_iff
#print axioms cert5
#print axioms cert7
#print axioms example_hyp
#print axioms example_strict
#print axioms sums_matched
#print axioms multiplier_matched
#print axioms Nineteen.exists_paired
#print axioms Nineteen.no_common
#print axioms Nineteen.no_triple
#print axioms Complementary.no_shared_of_constant
#print axioms power_no_shared
#print axioms two_pair_border
#print axioms BorderExample.test_even
#print axioms BorderExample.test_odd

example : HasHadamard 220 ∧ HasHadamard 308 := cyclic example_hyp
example : HasHadamard 220 ∧ HasHadamard 308 := two_pair_border BorderExample.test_even
example : HasHadamard 80 ∧ HasHadamard 112 := two_pair_border BorderExample.test_odd
