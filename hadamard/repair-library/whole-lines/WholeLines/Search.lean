import WholeLines.Normalize

/-! Completion from two finite arrays of pivot signs. -/

open Matrix
noncomputable section
namespace WholeLines.Oracle

variable {J K R C : Type*} [Fintype J] [Fintype K] [Fintype R] [Fintype C]
  [DecidableEq J] [DecidableEq K] [DecidableEq R] [DecidableEq C]
  {n : ℚ} {A : Matrix J K ℚ} {X X' : Matrix J C ℚ} {B B' : Matrix R K ℚ}
  {D D' : Matrix R C ℚ} {T : Matrix R R ℚ} {L : Matrix C C ℚ}

theorem orth_rows_iff (U : Matrix R R ℚ) :
    Orth U ↔ ∀ i j, (∑ k, U i k * U j k) = if i = j then 1 else 0 := by
  rw [Orth,mul_eq_one_comm]
  constructor
  · intro h i j
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] using
      congrArg (fun M : Matrix R R ℚ => M i j) h
  · intro h
    ext i j
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply] using h i j

def accepted (B : Matrix R K ℚ) (T S : Matrix R R ℚ) :=
  Signs S ∧ Orth (S * T) ∧ Signs (S * (T * B))

theorem search_iff (h : Gram n (fromBlocks A X B D)) (ha : Signs A)
    (hb : LinearIndependent ℚ B.row) (hx : LinearIndependent ℚ Xᵀ.row)
    {p : R → K} {q : C → J} (ht : B.submatrix id p * T = 1)
    (hl : Xᵀ.submatrix id q * L = 1) :
    Gram n (fromBlocks A X' B' D') ∧ Signs (fromBlocks A X' B' D') ↔
      ∃ (S : Matrix R R ℚ) (Z : Matrix C C ℚ), accepted B T S ∧ accepted Xᵀ L Z ∧
        B' = (S * T) * B ∧ X' = X * (Z * L)ᵀ ∧
        D' = (S * T) * D * (Z * L)ᵀ ∧ Signs D' := by
  constructor
  · rintro ⟨hg,hs⟩
    obtain ⟨U,V,hu,hv,rfl,rfl,rfl⟩ := (basis_iff h hb hx).mp hg
    have hsb : Signs (U * B) := fun i j => hs (.inr i) (.inl j)
    have hsx : Signs (V * Xᵀ) := by
      have he : Signs (X * Vᵀ) := fun i j => hs (.inl i) (.inr j)
      have hst : Signs (X * Vᵀ)ᵀ := fun i j => he j i
      simpa [transpose_mul] using hst
    obtain ⟨S,hs',ho,he,rfl⟩ := (pivot_search ht U).mp ⟨hu,hsb⟩
    obtain ⟨Z,hz,ho',he',rfl⟩ := (pivot_search hl V).mp ⟨hv,hsx⟩
    exact ⟨S,Z,⟨hs',ho,he⟩,⟨hz,ho',he'⟩,rfl,rfl,rfl,fun i j => hs (.inr i) (.inr j)⟩
  · rintro ⟨S,Z,⟨_,hu,hs⟩,⟨_,hv,hz⟩,rfl,rfl,rfl,hd⟩
    rw [← Matrix.mul_assoc] at hs hz
    have hsx : Signs (X * (Z * L)ᵀ) := by
      have he : Signs ((Z * L) * Xᵀ)ᵀ := fun i j => hz j i
      rwa [transpose_mul,transpose_transpose] at he
    exact (sign_test h ha hu hv hs hsx).mpr hd

end WholeLines.Oracle
