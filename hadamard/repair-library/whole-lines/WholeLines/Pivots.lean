import WholeLines.Oracle

/-! Finite pivot assignments, uniqueness and signed changes of the two bases. -/
open Matrix
noncomputable section
namespace WholeLines.Oracle

variable {J K R C : Type*} [Fintype J] [Fintype K] [Fintype R] [Fintype C]
  [DecidableEq R] [DecidableEq C]
  {X : Matrix J C ℚ} {B : Matrix R K ℚ} {D : Matrix R C ℚ}
  {U W : Matrix R R ℚ} {V Z : Matrix C C ℚ}

theorem pivots_exist (hb : LinearIndependent ℚ B.row) :
    ∃ (p : R → K) (T : Matrix R R ℚ), Function.Injective p ∧ B.submatrix id p * T = 1 := by
  classical
  obtain ⟨S,f,hf,hs,hi⟩ := exists_linearIndependent' ℚ B.col
  let _ : Fintype S := Fintype.ofInjective f hf
  have hc : Fintype.card S = Fintype.card R := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi,Set.finrank,hs,
      Matrix.finrank_span_range_col,hb.rank_matrix]
  let e := Fintype.equivOfCardEq hc.symm
  let p := f ∘ e
  have hi' : LinearIndependent ℚ (B.submatrix id p)ᵀ.row := hi.comp e e.injective
  have hr := hi'.rank_matrix
  rw [rank_transpose] at hr
  obtain ⟨T,ht⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hr)
  exact ⟨p,T,hf.comp e.injective,ht⟩

omit [Fintype K] in
theorem recover_basis {p : R → K} {T : Matrix R R ℚ} (ht : B.submatrix id p * T = 1)
    (P : Matrix R R ℚ) : (P * B).submatrix id p * T = P := by
  change P * (B.submatrix id p) * T = P
  rw [Matrix.mul_assoc,ht,Matrix.mul_one]

omit [Fintype K] in
theorem pivot_search {p : R → K} {T : Matrix R R ℚ} (ht : B.submatrix id p * T = 1)
    (U : Matrix R R ℚ) :
    Orth U ∧ Signs (U * B) ↔
      ∃ S : Matrix R R ℚ, Signs S ∧ Orth (S * T) ∧ Signs (S * (T * B)) ∧ U = S * T := by
  constructor
  · rintro ⟨ho,hs⟩
    refine ⟨(U * B).submatrix id p,fun i j => hs i (p j),?_⟩
    rw [← Matrix.mul_assoc,recover_basis ht]
    exact ⟨ho,hs,rfl⟩
  · rintro ⟨S,_,ho,hs,rfl⟩
    exact ⟨ho,by rwa [Matrix.mul_assoc]⟩

/-- A change of either basis acts on the corresponding border and on
the corner. With full rank, the border action determines the change. -/
theorem change_iff (hb : LinearIndependent ℚ B.row) (hx : LinearIndependent ℚ Xᵀ.row)
    (P : Matrix R R ℚ) (Q : Matrix C C ℚ) :
    (W * B = P * (U * B) ∧ X * Zᵀ = X * Vᵀ * Qᵀ ∧
      W * D * Zᵀ = P * (U * D * Vᵀ) * Qᵀ) ↔ W = P * U ∧ Z = Q * V := by
  constructor
  · rintro ⟨he,hf,_⟩
    refine ⟨cancel_border hb (by rwa [Matrix.mul_assoc]),cancel_border hx ?_⟩
    simpa [transpose_mul,Matrix.mul_assoc] using congrArg Matrix.transpose hf
  · rintro ⟨rfl,rfl⟩
    simp [Matrix.mul_assoc,transpose_mul]

/-- The signs and the two Gram equations on the blocks are exactly the
Hadamard test after identifying the row and column labels independently. -/
theorem gram_iff_hadamard [DecidableEq J] [DecidableEq K]
    {I : Type*} [Fintype I] [DecidableEq I] (hn : 0 < Fintype.card I)
    (e : J ≃ I) (f : K ≃ I) (H : Matrix I I ℚ) :
    Gram (order I) (H.submatrix e f) ∧ Signs (H.submatrix e f) ↔
      ButsonTowers.IsHadamard H := by
  have hr : H.submatrix e f * (H.submatrix e f)ᵀ = (H * Hᵀ).submatrix e e :=
    submatrix_mul_equiv H Hᵀ e f e
  have hc : (H.submatrix e f)ᵀ * H.submatrix e f = (Hᵀ * H).submatrix f f :=
    submatrix_mul_equiv Hᵀ H f e f
  unfold Gram
  rw [hr,hc]
  constructor
  · rintro ⟨⟨he,_⟩,hs⟩
    refine ⟨hn,fun i j => ?_,?_⟩
    · simpa [submatrix_apply] using hs (e.symm i) (f.symm j)
    · have hf := congrArg (fun M => M.submatrix e.symm e.symm) he
      simpa [Matrix.submatrix_smul,Matrix.submatrix_one_equiv,order] using hf
  · intro hh
    refine ⟨⟨?_,?_⟩,fun i j => hh.2.1 (e i) (f j)⟩
    · rw [hh.2.2]
      change order I • ((1 : Matrix I I ℚ).submatrix e e) = _
      rw [submatrix_one_equiv]
    · have he := (had_transpose hh).2.2
      rw [transpose_transpose] at he
      rw [he]
      change order I • ((1 : Matrix I I ℚ).submatrix f f) = _
      rw [submatrix_one_equiv]

end WholeLines.Oracle
