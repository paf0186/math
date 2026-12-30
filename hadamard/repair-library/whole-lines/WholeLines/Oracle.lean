import WholeLines.Borders

/-! The full-rank completion search on rational blocks. -/
open Matrix
noncomputable section
namespace WholeLines.Oracle

variable {J K R C : Type*} [Fintype J] [Fintype K] [Fintype R] [Fintype C]
  [DecidableEq J] [DecidableEq K] [DecidableEq R] [DecidableEq C]

def Orth (U : Matrix R R ℚ) := Uᵀ * U = 1

def Gram (n : ℚ) (Y : Matrix J K ℚ) :=
  Y * Yᵀ = n • (1 : Matrix J J ℚ) ∧ Yᵀ * Y = n • (1 : Matrix K K ℚ)

def Signs (Y : Matrix J K ℚ) := ∀ i j, Y i j = 1 ∨ Y i j = -1

variable {U : Matrix R R ℚ} {V : Matrix C C ℚ} {n : ℚ}
  {A : Matrix J K ℚ} {X X' : Matrix J C ℚ} {B B' : Matrix R K ℚ}
  {D D' : Matrix R C ℚ}

omit [DecidableEq K] in
theorem right_inverse (hb : LinearIndependent ℚ B.row) : ∃ L : Matrix K R ℚ, B * L = 1 :=
  mulVec_surjective_iff_exists_right_inverse.mp (mulVec_surjective_iff_rank_eq_card.mpr
    hb.rank_matrix)

omit [DecidableEq K] in
theorem factor (hb : LinearIndependent ℚ B.row) (hg : Bᵀ * B = B'ᵀ * B') :
    ∃ U : Matrix R R ℚ, Orth U ∧ B' = U * B := by
  obtain ⟨L,hl⟩ := right_inverse hb
  have he : (B' * L)ᵀ * B' = B := by
    rw [transpose_mul,Matrix.mul_assoc,← hg,← Matrix.mul_assoc,← transpose_mul,hl,transpose_one,Matrix.one_mul]
  have ho : (B' * L)ᵀ * (B' * L) = 1 := by rw [← Matrix.mul_assoc,he,hl]
  refine ⟨B' * L,ho,?_⟩
  calc
    B' = (B' * L) * (B' * L)ᵀ * B' := by rw [mul_eq_one_comm.mp ho,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,he]

omit [DecidableEq K] in
theorem cancel_border (hb : LinearIndependent ℚ B.row) {U W : Matrix R R ℚ}
    (he : U * B = W * B) : U = W := by
  obtain ⟨L,hl⟩ := right_inverse hb
  simpa [Matrix.mul_assoc,hl] using congrArg (· * L) he

theorem Gram.rotate {Y : Matrix J K ℚ} (h : Gram n Y) {P : Matrix J J ℚ}
    {Q : Matrix K K ℚ} (hp : Orth P) (hq : Orth Q) : Gram n (P * Y * Qᵀ) := by
  unfold Orth at hp hq
  constructor
  · rw [transpose_mul,transpose_transpose,transpose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Qᵀ,hq,Matrix.mul_one,Matrix.mul_assoc,← Matrix.mul_assoc Y,h.1,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,mul_eq_one_comm.mp hp]
  · rw [transpose_mul,transpose_transpose,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Q,
      ← Matrix.mul_assoc (Yᵀ * Pᵀ),Matrix.mul_assoc Yᵀ Pᵀ,hp,Matrix.mul_one,h.2,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,mul_eq_one_comm.mp hq]

theorem padded (J : Type*) [Fintype J] [DecidableEq J] (hu : Orth U) :
    Orth (fromBlocks (1 : Matrix J J ℚ) 0 0 U) := by
  simp [Orth,fromBlocks_transpose,fromBlocks_multiply,show Uᵀ * U = 1 from hu,fromBlocks_one]

theorem rotate_blocks (h : Gram n (fromBlocks A X B D)) (hu : Orth U) (hv : Orth V) :
    Gram n (fromBlocks A (X * Vᵀ) (U * B) (U * D * Vᵀ)) := by
  simpa only [fromBlocks_transpose,fromBlocks_multiply,transpose_one,transpose_zero,
    Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add] using
      h.rotate (padded J hu) (padded K hv)

theorem same_borders (h : Gram n (fromBlocks A X B D))
    (h' : Gram n (fromBlocks A X' B' D')) :
    Bᵀ * B = B'ᵀ * B' ∧ X * Xᵀ = X' * X'ᵀ := by
  have e := h.2.trans h'.2.symm
  have f := h.1.trans h'.1.symm
  rw [fromBlocks_transpose,fromBlocks_transpose,fromBlocks_multiply,
    fromBlocks_multiply,fromBlocks_inj] at e f
  exact ⟨add_left_cancel e.1,add_left_cancel f.1⟩

theorem same_corner (h : Gram n (fromBlocks A X B D))
    (h' : Gram n (fromBlocks A X B D')) (hx : LinearIndependent ℚ Xᵀ.row) :
    D = D' := by
  have e := h.1.trans h'.1.symm
  rw [fromBlocks_transpose,fromBlocks_transpose,fromBlocks_multiply,
    fromBlocks_multiply,fromBlocks_inj] at e
  have he : X * Dᵀ = X * D'ᵀ := add_left_cancel e.2.1
  obtain ⟨L,hl⟩ := right_inverse hx
  have hf := congrArg (fun Z => Zᵀ * L) he
  simpa [transpose_mul,Matrix.mul_assoc,hl] using hf

theorem basis_iff (h : Gram n (fromBlocks A X B D)) (hb : LinearIndependent ℚ B.row)
    (hx : LinearIndependent ℚ Xᵀ.row) :
    Gram n (fromBlocks A X' B' D') ↔
      ∃ (U : Matrix R R ℚ) (V : Matrix C C ℚ),
        Orth U ∧ Orth V ∧ B' = U * B ∧ X' = X * Vᵀ ∧ D' = U * D * Vᵀ := by
  constructor
  · intro h'
    obtain ⟨hg,hg'⟩ := same_borders h h'
    obtain ⟨P,hp,rfl⟩ := factor hb hg
    obtain ⟨Q,hq,he⟩ := factor hx (B' := X'ᵀ) (by simpa using hg')
    have he' : X' = X * Qᵀ := by simpa [transpose_mul] using congrArg Matrix.transpose he
    have hr : X'ᵀ.rank = Fintype.card C := by
      rw [← rank_transpose_mul_self,transpose_transpose,← hg',show X * Xᵀ = Xᵀᵀ * Xᵀ by simp,
        rank_transpose_mul_self]
      exact hx.rank_matrix
    have hx' : LinearIndependent ℚ X'ᵀ.row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      rw [Set.finrank,Matrix.finrank_span_range_row,hr]
    subst X'
    exact ⟨P,Q,hp,hq,rfl,rfl,same_corner h' (rotate_blocks h hp hq) hx'⟩
  · rintro ⟨P,Q,hp,hq,rfl,rfl,rfl⟩
    exact rotate_blocks h hp hq

theorem sign_test (h : Gram n (fromBlocks A X B D)) (ha : Signs A)
    (hu : Orth U) (hv : Orth V) (hb : Signs (U * B)) (hx : Signs (X * Vᵀ)) :
    (Gram n (fromBlocks A (X * Vᵀ) (U * B) (U * D * Vᵀ)) ∧
      Signs (fromBlocks A (X * Vᵀ) (U * B) (U * D * Vᵀ))) ↔ Signs (U * D * Vᵀ) := by
  refine ⟨fun he i j => he.2 (.inr i) (.inr j),fun hd => ⟨rotate_blocks h hu hv,?_⟩⟩
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hx i j
  · exact hb i j
  · exact hd i j

end WholeLines.Oracle
