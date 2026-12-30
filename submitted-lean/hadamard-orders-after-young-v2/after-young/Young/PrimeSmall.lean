import Young.Pattern
import Young.Mix
import Young.Auxiliary

/-! The matrix `V` in the pairing lemma of `compressed.tex`. -/
open Matrix
namespace Young

/-- Top rows see every left point and their own right point. Bottom rows see
every right point and their own left point. No row sees the two extra points. -/
def primeSmallSeen {a s : ℕ} (i : (Fin a ⊕ Fin a) × Fin s × Fin s)
    (l : ((Fin a ⊕ Fin a) ⊕ Bool) × Fin s) : Prop :=
  match i.1, l.1 with
  | .inl _, .inl (.inl _) => True
  | .inl x, .inl (.inr y) => x = y
  | .inr _, .inl (.inr _) => True
  | .inr x, .inl (.inl y) => x = y
  | _, _ => False

namespace PrimeSmall
variable {a s : ℕ}

abbrev Side (a s : ℕ) := Fin a × Fin s × Fin s

/-- `L ⊗ I`, where `L` acts on the point and the inner index. -/
noncomputable def left (L : Matrix (Fin s × Fin a) (Fin s × Fin a) ℝ) :
    Matrix (Side a s) (Side a s) ℝ :=
  Matrix.of fun u v => if u.2.2 = v.2.2 then L (u.2.1, u.1) (v.2.1, v.1) else 0

/-- `I ⊗ B`, where `B` acts on the copy index. -/
noncomputable def right (B : Matrix (Fin s) (Fin s) ℝ) :
    Matrix (Side a s) (Side a s) ℝ :=
  Matrix.of fun u v => if u.1 = v.1 then if u.2.1 = v.2.1 then B u.2.2 v.2.2 else 0 else 0

theorem leftGram {L : Matrix (Fin s × Fin a) (Fin s × Fin a) ℝ} {v : ℝ}
    (h : L * Lᵀ = v • 1) : left L * (left L)ᵀ = v • 1 := by
  ext ⟨x,g,i⟩ ⟨y,k,j⟩
  have e := congrArg (fun M : Matrix (Fin s × Fin a) (Fin s × Fin a) ℝ => M (g,x) (k,y)) h
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type] at e
  rw [Finset.sum_comm] at e
  by_cases hi : i = j
  · subst j
    simpa [left, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, and_comm] using e
  · simp [left, Matrix.mul_apply, Fintype.sum_prod_type, hi]

theorem rightGram {B : Matrix (Fin s) (Fin s) ℝ} {w : ℝ} (h : B * Bᵀ = w • 1) :
    right (a := a) B * (right B)ᵀ = w • 1 := by
  ext ⟨x,g,i⟩ ⟨y,k,j⟩
  have e := congrArg (fun M : Matrix (Fin s) (Fin s) ℝ => M i j) h
  by_cases hx : x = y
  · subst y
    by_cases hg : g = k
    · subst k
      simpa [right, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using e
    · simp [right, Matrix.mul_apply, Fintype.sum_prod_type, hg]
  · simp [right, Matrix.mul_apply, Fintype.sum_prod_type, hx]

theorem comm (L : Matrix (Fin s × Fin a) (Fin s × Fin a) ℝ) (B : Matrix (Fin s) (Fin s) ℝ) :
    left L * right B = right B * left L := by
  ext ⟨x,g,i⟩ ⟨y,k,j⟩
  simp [left, right, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]

/-- The label adds the inner index and the copy index. -/
def label [NeZero s] (j : (Fin a ⊕ Fin a) × Fin s × Fin s) :
    ((Fin a ⊕ Fin a) ⊕ Bool) × Fin s := (.inl j.1, j.2.1 + j.2.2)

theorem fullSum [NeZero s] (f : Fin a → Fin s → ℝ) (hf : ∀ z h, f z h ^ 2 = 1)
    (i : Fin s) (x : Fin a) (y : Fin s) :
    ∑ j : Side a s, (if j.1 = x ∧ j.2.1 + j.2.2 = y then
      (if i = j.2.2 then f j.1 j.2.1 else 0)^2 else 0) = 1 := by
  rw [Finset.sum_eq_single (x, y - i, i)]
  · simp [hf]
  · rintro ⟨z,h,j⟩ _ hn
    dsimp only
    by_cases hj : i = j
    · subst j
      rw [if_neg]
      rintro ⟨rfl,rfl⟩
      simp at hn
    · simp [hj]
  · simp

theorem ownSum [NeZero s] (f : Fin s → ℝ) (hf : ∀ i, f i ^ 2 = 1)
    (z : Fin a) (g : Fin s) (x : Fin a) (y : Fin s) :
    ∑ j : Side a s, (if j.1 = x ∧ j.2.1 + j.2.2 = y then
      (if z = j.1 then if g = j.2.1 then f j.2.2 else 0 else 0)^2 else 0) =
      @ite ℝ (z = x) (Classical.propDecidable _) 1 0 := by
  split_ifs with hx
  · subst x
    rw [Finset.sum_eq_single (z, g, y - g)]
    · simp [hf]
    · rintro ⟨z',h,j⟩ _ hn
      dsimp only
      by_cases hg : g = h
      · subst h
        rw [if_neg]
        rintro ⟨rfl,rfl⟩
        simp at hn
      · simp [hg]
    · simp
  · apply Finset.sum_eq_zero
    rintro ⟨z',h,j⟩ _
    dsimp only
    by_cases hz : z = z'
    · subst z'
      simp [hx]
    · simp [hz]

end PrimeSmall

open PrimeSmall in
theorem primeSmallPattern {a s : ℕ} (ha : 0 < a) (hs : 0 < s) (hh : H (s*a)) (hw : H s) :
    Pattern (s*(a+1)) (primeSmallSeen (a := a) (s := s)) := by
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨A,hA⟩ := hh
  obtain ⟨B,hB⟩ := hw
  let L := A.submatrix (finProdFinEquiv (m := s) (n := a)) finProdFinEquiv
  have gA : A * Aᵀ = ((s*a : ℕ) : ℝ) • 1 := by simpa using hA.mul_conjTranspose
  have gB : B * Bᵀ = (s : ℝ) • 1 := by simpa using hB.mul_conjTranspose
  have gL : L * Lᵀ = ((s*a : ℕ) : ℝ) • 1 := by
    rw [transpose_submatrix, submatrix_mul_equiv, gA, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, submatrix_one_equiv]
  have uL (u v) : L u v ∈ unitary ℝ := hA.apply_mem _ _
  have uB (u v) : B u v ∈ unitary ℝ := hB.apply_mem _ _
  have sq {x : ℝ} (h : x ∈ unitary ℝ) : x^2 = 1 := by simpa [pow_two] using h.1
  have neg {x : ℝ} (h : x ∈ unitary ℝ) : -x ∈ unitary ℝ := by
    constructor <;> simpa using h.1
  let e := Equiv.sumProdDistrib (Fin a) (Fin a) (Fin s × Fin s)
  refine ⟨(block (left L) (right B)).submatrix e e, label, ?_, ?_, ?_⟩
  · have g := blockGram (by exact_mod_cast (Nat.mul_pos hs ha).ne')
      (by exact_mod_cast hs.ne') (PrimeSmall.leftGram gL)
      (PrimeSmall.rightGram (a := a) gB) (comm L B)
    rw [transpose_submatrix, submatrix_mul_equiv, g, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, submatrix_one_equiv]
    congr 1
    push_cast
    ring
  · rintro ⟨z|z,g,i⟩ ⟨z'|z',g',i'⟩ <;>
      simp only [e, submatrix_apply, Equiv.sumProdDistrib_apply_left,
        Equiv.sumProdDistrib_apply_right, block, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, left, right, transpose_apply,
        Matrix.neg_apply, of_apply] <;>
      split_ifs <;> first | exact .inl neg_zero | exact .inl (Eq.refl 0) | right
    · exact uL _ _
    · exact uB _ _
    · exact uB _ _
    · exact neg (uL _ _)
  · intro r l
    rw [← e.symm.sum_comp]
    obtain ⟨z|z,g,i⟩ := r <;> obtain ⟨(x|x)|b,y⟩ := l <;>
      simp only [e, Fintype.sum_sum_type, submatrix_apply, Equiv.apply_symm_apply,
        Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
        Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
        label, primeSmallSeen, block, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, left, right, transpose_apply,
        Matrix.neg_apply, of_apply, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, if_false, Finset.sum_const_zero, add_zero, zero_add, neg_sq]
    · refine Eq.trans ?_ (if_pos trivial).symm
      exact fullSum (fun z' h => L (g,z) (h,z')) (fun _ _ => sq (uL _ _)) i x y
    · exact ownSum (fun j => B i j) (fun _ => sq (uB _ _)) z g x y
    · exact (if_neg not_false).symm
    · refine Eq.trans ?_ (ownSum (fun j => B j i) (fun _ => sq (uB _ _)) z g x y)
      simp only [eq_comm]
    · refine Eq.trans ?_ (if_pos trivial).symm
      simpa only [eq_comm] using
        fullSum (fun z' h => L (h,z') (g,z)) (fun _ _ => sq (uL _ _)) i x y
    · exact (if_neg not_false).symm

end Young
