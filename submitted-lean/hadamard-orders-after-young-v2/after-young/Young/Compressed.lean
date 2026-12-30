import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Matrix
open scoped Kronecker

namespace Young
variable {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

/-- The identities of the signed permutation lemma; `R` is assumed orthogonal. -/
structure CompressedPair (D R : Matrix n n ℝ) (q ε : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  gram : D * Dᵀ = q • 1
  transpose : Dᵀ = ε • D
  anti : R * D = -(D * R)
  square : R * R = (-ε) • 1
  orthogonal : R * Rᵀ = 1

/-- The properties of the matrix `B` used by the product rule. -/
structure CompressedTwist (B : Matrix k k ℝ) (ε : ℝ) : Prop where
  transpose : Bᵀ = (-ε) • B
  orthogonal : B * Bᵀ = 1

/-- The invariant: Gram identities with weights `l` and `w`, and `S = H * Uᵀ`
symmetric and commuting with `J`. -/
structure CompressedState (J H U : Matrix k k ℝ) (l w : ℝ) : Prop where
  gramH : H * Hᵀ = l • 1
  gramU : U * Uᵀ = w • 1
  symm : (H * Uᵀ)ᵀ = H * Uᵀ
  comm : Commute (H * Uᵀ) J

/-- `J_m = I_m ⊗ [[0, 1], [-1, 0]]`. -/
def compressedJ (m : Type*) [DecidableEq m] : Matrix (m × Fin 2) (m × Fin 2) ℝ :=
  (1 : Matrix m m ℝ) ⊗ₖ !![0, 1; -1, 0]

/-- `B = I` if `ε = -1`, and `B = J` otherwise. -/
noncomputable def compressedB (J : Matrix k k ℝ) (ε : ℝ) : Matrix k k ℝ :=
  if ε = -1 then 1 else J

/-- `U' = D ⊗ H + I ⊗ B U`. -/
def compressedU (D : Matrix n n ℝ) (B H U : Matrix k k ℝ) : Matrix (n × k) (n × k) ℝ :=
  D ⊗ₖ H + (1 : Matrix n n ℝ) ⊗ₖ (B * U)

/-- `H' = (R ⊗ B) (D ⊗ H + I ⊗ B H)`. -/
def compressedH (D R : Matrix n n ℝ) (B H : Matrix k k ℝ) : Matrix (n × k) (n × k) ℝ :=
  (R ⊗ₖ B) * (D ⊗ₖ H + (1 : Matrix n n ℝ) ⊗ₖ (B * H))

omit [Fintype m] in
theorem compressedJ_transpose : (compressedJ m)ᵀ = -compressedJ m := by
  have h : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = (-1 : ℝ) • !![0, 1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [compressedJ, ← kroneckerMap_transpose, h, transpose_one, kronecker_smul, neg_one_smul]

theorem compressedJ_orthogonal : compressedJ m * (compressedJ m)ᵀ = 1 := by
  have h : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 1; -1, 0])ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [compressedJ, ← kroneckerMap_transpose, ← mul_kronecker_mul, h, transpose_one, one_mul,
    one_kronecker_one]

omit [Fintype n] [Fintype m] in
/-- `I ⊗ J_m` is `J_{m'}` after reassociating the index. -/
theorem compressedJ_prod :
    ((1 : Matrix n n ℝ) ⊗ₖ compressedJ m).submatrix (Equiv.prodAssoc n m (Fin 2))
      (Equiv.prodAssoc n m (Fin 2)) = compressedJ (n × m) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [compressedJ, kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem compressedB_twist {J : Matrix k k ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ht : Jᵀ = -J) (ho : J * Jᵀ = 1) : CompressedTwist (compressedB J ε) ε := by
  rcases hε with rfl | rfl
  · have h : compressedB J 1 = J := if_neg (by norm_num)
    rw [h]
    exact ⟨by rw [ht, neg_one_smul], ho⟩
  · have h : compressedB J (-1) = 1 := if_pos rfl
    rw [h]
    exact ⟨by simp, by simp⟩

theorem compressedB_comm {J S : Matrix k k ℝ} (ε : ℝ) (h : Commute S J) :
    Commute S (compressedB J ε) := by
  unfold compressedB
  split_ifs
  · exact Commute.one_right S
  · exact h

theorem compressedB_comm_J (J : Matrix k k ℝ) (ε : ℝ) : Commute (compressedB J ε) J :=
  (compressedB_comm ε (Commute.refl J)).symm

namespace CompressedPair
variable {D R : Matrix n n ℝ} {q ε : ℝ}

theorem eps_sq (h : CompressedPair D R q ε) : ε * ε = 1 := by
  rcases h.sign with rfl | rfl <;> norm_num

theorem R_transpose (h : CompressedPair D R q ε) : Rᵀ = (-ε) • R := by
  have h1 : Rᵀ * R = 1 := mul_eq_one_comm.mp h.orthogonal
  have h2 : Rᵀ * (R * R) = R := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [h.square, Matrix.mul_smul, Matrix.mul_one] at h2
  calc Rᵀ = ((-ε) * (-ε)) • Rᵀ := by rw [neg_mul_neg, h.eps_sq, one_smul]
    _ = (-ε) • R := by rw [mul_smul, h2]

theorem RD_symm (h : CompressedPair D R q ε) : (R * D)ᵀ = R * D := by
  rw [transpose_mul, h.transpose, h.R_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_neg, h.eps_sq, neg_one_smul, h.anti]

end CompressedPair

variable {D R : Matrix n n ℝ} {B J H U : Matrix k k ℝ} {q ε l w : ℝ}

omit [DecidableEq k] in
/-- The product of two matrices of the form `D ⊗ H + I ⊗ B U`. -/
theorem compressed_expand (hD : CompressedPair D R q ε) (X Y : Matrix k k ℝ) :
    (D ⊗ₖ H + (1 : Matrix n n ℝ) ⊗ₖ X) * (D ⊗ₖ H + (1 : Matrix n n ℝ) ⊗ₖ Y)ᵀ =
      (1 : Matrix n n ℝ) ⊗ₖ (q • (H * Hᵀ) + X * Yᵀ) +
        D ⊗ₖ (H * Yᵀ + ε • (X * Hᵀ)) := by
  rw [transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [← mul_kronecker_mul, hD.gram, Matrix.mul_one, Matrix.one_mul]
  rw [hD.transpose]
  simp only [kronecker_add, smul_kronecker, kronecker_smul]
  abel

theorem compressedU_gram (hD : CompressedPair D R q ε) (hB : CompressedTwist B ε)
    (hs : CompressedState J H U l w) (hc : Commute (H * Uᵀ) B) :
    compressedU D B H U * (compressedU D B H U)ᵀ = (q * l + w) • 1 := by
  have hS : U * Hᵀ = H * Uᵀ := by simpa using hs.symm
  have hx : H * (B * U)ᵀ + ε • (B * U * Hᵀ) = 0 := by
    rw [transpose_mul, ← Matrix.mul_assoc, hB.transpose, Matrix.mul_assoc B, hS, Matrix.mul_smul,
      hc.eq, ← add_smul]
    simp
  have hd : B * U * (B * U)ᵀ = w • 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hs.gramU, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hB.orthogonal]
  rw [compressedU, compressed_expand hD, hx, hd, hs.gramH, smul_smul, ← add_smul,
    kronecker_zero, add_zero, kronecker_smul, one_kronecker_one]

theorem compressedH_gram (hD : CompressedPair D R q ε) (hB : CompressedTwist B ε)
    (hH : H * Hᵀ = l • 1) :
    compressedH D R B H * (compressedH D R B H)ᵀ = ((q + 1) * l) • 1 := by
  have hx : H * (B * H)ᵀ + ε • (B * H * Hᵀ) = 0 := by
    rw [transpose_mul, ← Matrix.mul_assoc, hB.transpose, Matrix.mul_assoc B, hH]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [← add_smul]
    simp [mul_comm]
  have hd : B * H * (B * H)ᵀ = l • 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H, hH, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hB.orthogonal]
  rw [compressedH, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (_ + _),
    compressed_expand hD, hx, hd, hH, smul_smul, ← add_smul, kronecker_zero, add_zero,
    kronecker_smul, one_kronecker_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    ← kroneckerMap_transpose, ← mul_kronecker_mul, hD.orthogonal, hB.orthogonal,
    one_kronecker_one]
  congr 1
  ring

/-- First displayed form of `S' = H' U'ᵀ`. -/
theorem compressed_cross_factored (hD : CompressedPair D R q ε) (hB : CompressedTwist B ε)
    (hs : CompressedState J H U l w) (hc : Commute (H * Uᵀ) B) :
    compressedH D R B H * (compressedU D B H U)ᵀ =
      (R ⊗ₖ B) * ((1 : Matrix n n ℝ) ⊗ₖ ((q * l) • 1 + H * Uᵀ) +
        D ⊗ₖ ((H * Uᵀ - l • 1) * Bᵀ)) := by
  have hx : H * (B * U)ᵀ + ε • (B * H * Hᵀ) = (H * Uᵀ - l • 1) * Bᵀ := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B, hs.gramH, Matrix.sub_mul,
      hB.transpose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [neg_mul, neg_smul (ε * l), sub_neg_eq_add]
  have hd : B * H * (B * U)ᵀ = H * Uᵀ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H, ← Matrix.mul_assoc B, ← hc.eq,
      Matrix.mul_assoc, hB.orthogonal, Matrix.mul_one]
  rw [compressedH, compressedU, Matrix.mul_assoc, compressed_expand hD, hx, hd, hs.gramH,
    smul_smul]

/-- Second displayed form of `S' = H' U'ᵀ`. -/
theorem compressed_cross (hD : CompressedPair D R q ε) (hB : CompressedTwist B ε)
    (hs : CompressedState J H U l w) (hc : Commute (H * Uᵀ) B) :
    compressedH D R B H * (compressedU D B H U)ᵀ =
      R ⊗ₖ (B * ((q * l) • 1 + H * Uᵀ)) + (R * D) ⊗ₖ (H * Uᵀ - l • 1) := by
  have hc' : Commute (H * Uᵀ - l • 1) B :=
    hc.sub_left ((Commute.one_left B).smul_left l)
  rw [compressed_cross_factored hD hB hs hc, Matrix.mul_add, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc B, ← hc'.eq, Matrix.mul_assoc _ B,
    hB.orthogonal, Matrix.mul_one]

theorem compressed_cross_symm (hD : CompressedPair D R q ε) (hB : CompressedTwist B ε)
    (hs : CompressedState J H U l w) (hc : Commute (H * Uᵀ) B) :
    (compressedH D R B H * (compressedU D B H U)ᵀ)ᵀ =
      compressedH D R B H * (compressedU D B H U)ᵀ := by
  have hc' : Commute ((q * l) • 1 + H * Uᵀ) B :=
    ((Commute.one_left B).smul_left (q * l)).add_left hc
  rw [compressed_cross hD hB hs hc, transpose_add, ← kroneckerMap_transpose,
    ← kroneckerMap_transpose, hD.RD_symm, hD.R_transpose, transpose_mul, transpose_add,
    transpose_sub, hs.symm, transpose_smul, transpose_smul, transpose_one, hB.transpose,
    Matrix.mul_smul, hc'.eq, smul_kronecker, kronecker_smul, smul_smul, neg_mul_neg, hD.eps_sq,
    one_smul]

theorem compressed_cross_comm (hD : CompressedPair D R q ε) (hB : CompressedTwist B ε)
    (hs : CompressedState J H U l w) (hc : Commute (H * Uᵀ) B) (hJ : Commute B J) :
    Commute (compressedH D R B H * (compressedU D B H U)ᵀ) ((1 : Matrix n n ℝ) ⊗ₖ J) := by
  have key (A : Matrix n n ℝ) {X : Matrix k k ℝ} (h : Commute X J) :
      Commute (A ⊗ₖ X) ((1 : Matrix n n ℝ) ⊗ₖ J) := by
    rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, h.eq, Matrix.mul_one,
      Matrix.one_mul]
  have h1 (c : ℝ) : Commute (c • (1 : Matrix k k ℝ)) J := (Commute.one_left J).smul_left c
  rw [compressed_cross hD hB hs hc]
  exact (key R (hJ.mul_left ((h1 _).add_left hs.comm))).add_left
    (key _ (hs.comm.sub_left (h1 _)))

/-- The product rule for any skew orthogonal `J`, with `B` chosen from the sign `ε`. -/
theorem compressed_product (hD : CompressedPair D R q ε) (ht : Jᵀ = -J) (ho : J * Jᵀ = 1)
    (hs : CompressedState J H U l w) :
    CompressedState ((1 : Matrix n n ℝ) ⊗ₖ J) (compressedH D R (compressedB J ε) H)
      (compressedU D (compressedB J ε) H U) ((q + 1) * l) (q * l + w) := by
  have hB := compressedB_twist hD.sign ht ho
  have hc := compressedB_comm ε hs.comm
  exact ⟨compressedH_gram hD hB hs.gramH, compressedU_gram hD hB hs hc,
    compressed_cross_symm hD hB hs hc,
    compressed_cross_comm hD hB hs hc (compressedB_comm_J J ε)⟩

/-- The product rule with block size two and the weights of the paper:
`2m` and `2(m - 1)` become `2m'` and `2(m' - 1)`, where `m' = (q + 1)m`. -/
theorem compressed_product_two {H U : Matrix (m × Fin 2) (m × Fin 2) ℝ}
    (hD : CompressedPair D R q ε) (hq : q + 1 = Fintype.card n)
    (hs : CompressedState (compressedJ m) H U (2 * Fintype.card m)
      (2 * (Fintype.card m - 1))) :
    CompressedState ((1 : Matrix n n ℝ) ⊗ₖ compressedJ m)
      (compressedH D R (compressedB (compressedJ m) ε) H)
      (compressedU D (compressedB (compressedJ m) ε) H U)
      (2 * Fintype.card (n × m)) (2 * (Fintype.card (n × m) - 1)) := by
  have h := compressed_product hD compressedJ_transpose compressedJ_orthogonal hs
  have hl : (2 * Fintype.card (n × m) : ℝ) = (q + 1) * (2 * Fintype.card m) := by
    rw [Fintype.card_prod, Nat.cast_mul, hq]; ring
  have hw : (2 * (Fintype.card (n × m) - 1) : ℝ) =
      q * (2 * Fintype.card m) + 2 * (Fintype.card m - 1) := by
    rw [Fintype.card_prod, Nat.cast_mul, ← hq]; ring
  rw [hl, hw]
  exact h

/-- The invariant is unchanged by relabelling the index. -/
theorem CompressedState.reindex {k' : Type*} [Fintype k'] [DecidableEq k'] (e : k' ≃ k)
    (hs : CompressedState J H U l w) :
    CompressedState (J.submatrix e e) (H.submatrix e e) (U.submatrix e e) l w := by
  have hS : H.submatrix e e * (U.submatrix e e)ᵀ = (H * Uᵀ).submatrix e e := by
    rw [transpose_submatrix, submatrix_mul_equiv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_submatrix, submatrix_mul_equiv, hs.gramH, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, submatrix_one_equiv]
  · rw [transpose_submatrix, submatrix_mul_equiv, hs.gramU, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, submatrix_one_equiv]
  · rw [hS, transpose_submatrix, hs.symm]
  · rw [hS, Commute, SemiconjBy, submatrix_mul_equiv, submatrix_mul_equiv, hs.comm.eq]

/-- The product rule with the new index written as `(n × m) × Fin 2`, so that it can be
applied repeatedly. -/
theorem compressed_product_two_reindex {H U : Matrix (m × Fin 2) (m × Fin 2) ℝ}
    (hD : CompressedPair D R q ε) (hq : q + 1 = Fintype.card n)
    (hs : CompressedState (compressedJ m) H U (2 * Fintype.card m)
      (2 * (Fintype.card m - 1))) :
    CompressedState (compressedJ (n × m))
      ((compressedH D R (compressedB (compressedJ m) ε) H).submatrix
        (Equiv.prodAssoc n m (Fin 2)) (Equiv.prodAssoc n m (Fin 2)))
      ((compressedU D (compressedB (compressedJ m) ε) H U).submatrix
        (Equiv.prodAssoc n m (Fin 2)) (Equiv.prodAssoc n m (Fin 2)))
      (2 * Fintype.card (n × m)) (2 * (Fintype.card (n × m) - 1)) := by
  rw [← compressedJ_prod]
  exact (compressed_product_two hD hq hs).reindex _

end Young
