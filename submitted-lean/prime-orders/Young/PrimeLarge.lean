import Young.Pattern
import Young.Mix
import Young.Auxiliary

/-! The large copies in the filling lemma: a conference matrix on either side,
tensored with a Walsh matrix and an identity. -/
open Matrix
open scoped Kronecker
namespace Young

/-- A row omits its own base point, and sees no point private to the other side. -/
def primeLargeSeen {a s : ℕ} (i : ((Fin a ⊕ Bool) ⊕ (Fin a ⊕ Bool)) × Fin s × Fin s)
    (l : ((Fin a ⊕ Fin a) ⊕ Bool) × Fin s) : Prop :=
  match i.1, l.1 with
  | .inl x, .inl (.inl y) => x ≠ .inl y
  | .inl _, .inl (.inr _) => False
  | .inr _, .inl (.inl _) => False
  | .inr x, .inl (.inr y) => x ≠ .inl y
  | .inl x, .inr b => x ≠ .inr b
  | .inr x, .inr b => x ≠ .inr b

namespace PrimeLarge

/-- The base point of a column, with the two spare points shared by both sides. -/
def base {a : ℕ} : (Fin a ⊕ Bool) ⊕ (Fin a ⊕ Bool) → (Fin a ⊕ Fin a) ⊕ Bool
  | .inl (.inl y) => .inl (.inl y)
  | .inr (.inl y) => .inl (.inr y)
  | .inl (.inr b) => .inr b
  | .inr (.inr b) => .inr b

theorem conference_sq {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (C : Conference ι p) (x y : ι) : C.mat x y ^ 2 = if x ≠ y then 1 else 0 := by
  by_cases h : x = y
  · simp [h, C.diag]
  · simpa [h, pow_two] using (C.sign x y h).1

/-- Summing over the within-block column index and the copy leaves one column
at each base point. -/
theorem fiber {ι κ : Type} [Fintype ι] [DecidableEq κ] {s : ℕ} (D : Matrix ι ι ℝ)
    {W : Matrix (Fin s) (Fin s) ℝ} (hw : ∀ i j, W i j ^ 2 = 1) (f : ι → κ)
    (x : ι) (i c : Fin s) (z : κ) (t : Fin s) :
    ∑ j : ι × Fin s × Fin s, (if (f j.1, j.2.1) = (z, t) then
      ((D ⊗ₖ (W ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℝ))) (x, i, c) j) ^ 2 else 0) =
      ∑ y, if f y = z then D x y ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (t, c)]
  · simp [mul_pow, hw]
  · rintro ⟨j, k⟩ - ne
    by_cases hj : j = t
    · subst j
      have hk : c ≠ k := fun h => ne (by rw [h])
      simp [hk]
    · simp [hj]
  · simp

end PrimeLarge

open PrimeLarge in
set_option linter.unusedVariables false in
theorem primeLargePattern {a s : ℕ} (ha : 0 < a) (hs : 0 < s) (hp : (a+1).Prime)
    (ho : Odd (a+1)) (hw : H s) :
    Pattern (s*(a+1)) (primeLargeSeen (a := a) (s := s)) := by
  classical
  obtain ⟨W, hW⟩ := hw
  obtain ⟨C⟩ := primeConference hp ho (Fin a ⊕ Bool) (by simp)
  have cg : C.mat * C.matᵀ = ((a+1 : ℕ) : ℝ) • 1 := by
    ext i j
    simp [Matrix.mul_apply, C.gram, Matrix.one_apply]
  have wg : W * Wᵀ = (s : ℝ) • 1 := by simpa using hW.mul_conjTranspose
  have ws (i j) : W i j ^ 2 = 1 := by simpa [pow_two] using (hW.apply_mem i j).1
  have cs := conference_sq C
  have entry (x y) : Aux.direct C.mat C.mat x y = 0 ∨
      Aux.direct C.mat C.mat x y ∈ unitary ℝ := by
    have h (x y) : C.mat x y = 0 ∨ C.mat x y ∈ unitary ℝ := by
      by_cases he : x = y
      · exact .inl (he ▸ C.diag x)
      · exact .inr (C.sign x y he)
    rcases x with x | x <;> rcases y with y | y
    · exact h x y
    · exact .inl rfl
    · exact .inl rfl
    · exact h x y
  refine ⟨Aux.direct C.mat C.mat ⊗ₖ (W ⊗ₖ 1), fun j => (base j.1, j.2.1), ?_, ?_, ?_⟩
  · rw [← kroneckerMap_transpose, ← kroneckerMap_transpose, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Aux.directGram cg cg, wg, transpose_one, mul_one,
      smul_kronecker, smul_kronecker, kronecker_smul, one_kronecker_one,
      one_kronecker_one, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨x, i, c⟩ ⟨y, j, k⟩
    simp only [kroneckerMap_apply]
    rcases entry x y with h | h
    · simp [h]
    by_cases hk : c = k
    · subst k
      right
      simpa using mul_mem h (hW.apply_mem i j)
    · simp [hk]
  · rintro ⟨x, i, c⟩ ⟨z, t⟩
    refine (fiber _ ws base x i c z t).trans ?_
    rcases x with x | x <;> rcases z with (z | z) | z <;>
      simp [Fintype.sum_sum_type, base, Aux.direct, cs, primeLargeSeen] <;>
      split_ifs with h <;>
      first | exact (if_neg (not_not_intro h)).symm | exact (if_pos h).symm

end Young
