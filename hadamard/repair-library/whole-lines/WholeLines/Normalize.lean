import WholeLines.Pivots

/-! Fixing the sign at one pivot removes precisely the independent row signs. -/
open Matrix
noncomputable section
namespace WholeLines.Oracle

variable {K R : Type*} [Fintype R] [DecidableEq R]
  {B : Matrix R K ℚ} {U W : Matrix R R ℚ}

def relabel (p : Equiv.Perm R) (s : R → ℚ) : Matrix R R ℚ :=
  fun i j => if p i = j then s i else 0

theorem relabel_mul (p : Equiv.Perm R) (s : R → ℚ) (Y : Matrix R K ℚ) (i : R) (j : K) :
    (relabel p s * Y) i j = s i * Y (p i) j := by
  simp [relabel,Matrix.mul_apply,ite_mul]

theorem relabel_orth (p : Equiv.Perm R) {s : R → ℚ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Orth (relabel p s) := by
  apply mul_eq_one_comm.mp
  ext i j
  rw [relabel_mul,transpose_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rcases hs i with he|he <;> simp [relabel,he]
  · simp [relabel,h,Ne.symm h]

theorem Orth.mul {P : Matrix R R ℚ} (hp : Orth P) (hu : Orth U) : Orth (P * U) := by
  unfold Orth at *
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,hp,Matrix.one_mul,hu]

theorem relabel_signs (p : Equiv.Perm R) {s : R → ℚ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hb : Signs B) : Signs (relabel p s * B) := by
  intro i j
  rw [relabel_mul]
  rcases hs i with he|he <;> rcases hb (p i) j with hf|hf <;> simp [he,hf]

/-- In the nonempty case choose any first pivot column. -/
theorem positive_pivot (ho : Orth U) (hb : Signs (U * B)) (j : K) :
    ∃ s : R → ℚ, (∀ i, s i = 1 ∨ s i = -1) ∧
      let W := relabel (Equiv.refl R) s * U
      Orth W ∧ Signs (W * B) ∧ ∀ i, (W * B) i j = 1 := by
  let s (i : R) := (U * B) i j
  have hs (i : R) : s i = 1 ∨ s i = -1 := hb i j
  refine ⟨s,hs,(relabel_orth _ hs).mul ho,?_,?_⟩
  · rw [Matrix.mul_assoc]
    exact relabel_signs _ hs hb
  · intro i
    rw [Matrix.mul_assoc,relabel_mul,Equiv.refl_apply]
    change s i * s i = 1
    rcases hs i with e|e <;> norm_num [e]

theorem normalized_iff (j : K) (hu : ∀ i, (U * B) i j = 1) (hw : ∀ i, (W * B) i j = 1)
    (p : Equiv.Perm R) (s : R → ℚ) :
    W = relabel p s * U ↔ (∀ i, s i = 1) ∧ (∀ i k, W i k = U (p i) k) := by
  constructor
  · intro he
    have hs (i : R) : s i = 1 := by
      have h := hw i
      rw [he,Matrix.mul_assoc,relabel_mul,hu,mul_one] at h
      exact h
    exact ⟨hs,fun i k => by rw [he,relabel_mul,hs,one_mul]⟩
  · rintro ⟨hs,h⟩
    ext i k
    rw [relabel_mul,hs,one_mul,h]

omit [Fintype R] [DecidableEq R] in
theorem empty_basis [IsEmpty R] : U = W := by
  ext i
  exact isEmptyElim i

end WholeLines.Oracle
