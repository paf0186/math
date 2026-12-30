import NearMiss

/-! Statements and axioms of the machine-checked results of the note
"Sign matrices with Gram error below 16n are within two entries of a
Hadamard matrix". Each block is headed by the number of the result in
the note. The definitions used in the statements are printed first. -/

open NearMiss

/- Definitions used in the statements. -/
#print Mat
#print IsSign
#print IsHadamard
#print rowDot
#print changed
#print k
#print d
#print offDiag
#print E
#print gramError
#print distances
#print minDist
#print Cutoff.defect
#print Cutoff.flip
#print Cutoff.score
#print Cutoff.homogeneous
#print Cutoff.singletonSide
#print Cutoff.pairSide
#print Cutoff.doubleCase
#print Cutoff.MarkFlip
#print Cutoff.HomogeneousGap
#print Cutoff.neighbors
#print Cutoff.active
#print RowMatching
#print reverseRect
#print IsSkewHadamard
#print Family.split
#print Family.block
#print Family.diagPart
#print Family.nearPart
#print Family.exactPart
#print familyX
#print familyY
#print skewDouble
#print halfSwap
#print halfSwapMatrix
#print obstruction
#print Eight.unpack
#print Eight.H
#print Eight.X
#print Eight.ent
#print Mark.unpack
#print Mark.A
#print Mark.repaired
#print Mark.index
#print Mark.tensor
#print Matrix.IsHadamard

/- Theorem 1.1 -/
#check @threshold
#print axioms threshold

/- Corollary 1.2 -/
#check @exists_iff
#print axioms exists_iff

/- Theorem 1.3 -/
#check @familyX_sign
#print axioms familyX_sign
#check @familyX_rowGram
#print axioms familyX_rowGram
#check @familyX_colGram
#print axioms familyX_colGram
#check @halfSwap_ne
#print axioms halfSwap_ne
#check @halfSwap_involutive
#print axioms halfSwap_involutive
#check @familyX_gramError
#print axioms familyX_gramError
#check @familyY_hadamard
#print axioms familyY_hadamard
#check @familyXY_changed
#print axioms familyXY_changed
#check @familyXY_d
#print axioms familyXY_d
#check @familyX_d_le
#print axioms familyX_d_le
#check @familyX_minDist
#print axioms familyX_minDist
#check @family_obstruction
#print axioms family_obstruction
#check @IsSkewHadamard.double
#print axioms IsSkewHadamard.double
#check @exists_skew_pow
#print axioms exists_skew_pow
#check @exists_obstruction
#print axioms exists_obstruction

/- Corollary 1.4 -/
#check @sharp_skew
#print axioms sharp_skew
#check @sharp_pow
#print axioms sharp_pow

/- Lemma 3.1 -/
#check @Cutoff.mark_flip
#print axioms Cutoff.mark_flip

/- Lemma 3.2 -/
#check @Cutoff.degree_bound
#print axioms Cutoff.degree_bound

/- Corollary 3.3 -/
#check @Cutoff.homogeneous_gap
#print axioms Cutoff.homogeneous_gap

/- Proposition 4.1 -/
#check @abs_rowDot_le_symmDiff
#print axioms abs_rowDot_le_symmDiff
#check @abs_rowDot_le
#print axioms abs_rowDot_le

/- Theorem 4.2 -/
#check @Sharp.row_bounds
#print axioms Sharp.row_bounds
#check @Sharp.bounds
#print axioms Sharp.bounds
#check @Sharp.nearest
#print axioms Sharp.nearest

/- Corollary 4.3 -/
#check @Cutoff.separation
#print axioms Cutoff.separation

/- Lemma 5.1 -/
#check @Cutoff.homogeneous_stall
#print axioms Cutoff.homogeneous_stall

/- Lemma 5.2 -/
#check @Cutoff.singleton_recovery
#print axioms Cutoff.singleton_recovery

/- Lemma 5.3 -/
#check @Cutoff.double_improvement
#print axioms Cutoff.double_improvement

/- Proposition 5.4 -/
#check @order_eight
#print axioms order_eight
#check @two_rows
#print axioms two_rows
#check @Eight.H_sylvester
#print axioms Eight.H_sylvester

/- Theorem 6.1 -/
#check @gramError_le_reverseRect
#print axioms gramError_le_reverseRect
#check @RowMatching.of_partner
#print axioms RowMatching.of_partner

/- Proposition 7.1 -/
#check @Mark.lower
#print axioms Mark.lower
#check @Mark.witness
#print axioms Mark.witness
#check @Mark.witness_distance
#print axioms Mark.witness_distance
#check @Mark.optimal
#print axioms Mark.optimal
