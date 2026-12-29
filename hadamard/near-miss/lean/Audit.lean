import NearMiss

open NearMiss

#print Mat
#print IsSign
#print IsHadamard
#print rowDot
#print changed
#print k
#print d
#print offDiag
#print absSum
#print E
#print gramError
#print distances
#print minDist

/- NearMiss/Basic.lean -/
#check IsSign.transpose
#print axioms IsSign.transpose
#check rowDot_eq_mul
#print axioms rowDot_eq_mul
#check rowDot_comm
#print axioms rowDot_comm
#check IsSign.rowDot_self
#print axioms IsSign.rowDot_self
#check IsHadamard.rowDot_eq
#print axioms IsHadamard.rowDot_eq
#check IsHadamard.transpose_mul
#print axioms IsHadamard.transpose_mul
#check IsHadamard.transpose
#print axioms IsHadamard.transpose
#check k_nonneg
#print axioms k_nonneg
#check d_nonneg
#print axioms d_nonneg
#check offDiag_eq
#print axioms offDiag_eq
#check E_eq_gramError
#print axioms E_eq_gramError

/- NearMiss/Bounds.lean -/
#check abs_rowDot_le_symmDiff
#print axioms abs_rowDot_le_symmDiff
#check abs_rowDot_le
#print axioms abs_rowDot_le
#check offDiag_mono
#print axioms offDiag_mono
#check offDiag_mul
#print axioms offDiag_mul
#check offDiag_add_rows
#print axioms offDiag_add_rows
#check absSum_le
#print axioms absSum_le
#check k_add_k_le_d
#print axioms k_add_k_le_d
#check E_le
#print axioms E_le
#check gramError_le
#print axioms gramError_le

/- NearMiss/Invariance.lean -/
#check IsSign.perm
#print axioms IsSign.perm
#check IsHadamard.perm
#print axioms IsHadamard.perm
#check rowDot_perm
#print axioms rowDot_perm
#check offDiag_perm
#print axioms offDiag_perm
#check E_perm
#print axioms E_perm
#check gramError_perm
#print axioms gramError_perm
#check k_perm
#print axioms k_perm
#check d_perm
#print axioms d_perm
#check distances_perm
#print axioms distances_perm
#check minDist_perm
#print axioms minDist_perm
#check minDist_spec
#print axioms minDist_spec
#check E_transpose
#print axioms E_transpose
#check gramError_transpose
#print axioms gramError_transpose

/- NearMiss.lean -/
#check minDist_bounds
#print axioms minDist_bounds
