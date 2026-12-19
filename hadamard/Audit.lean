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
