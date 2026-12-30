import Young.Pattern
import Young.Inputs

/-! The larger matrices in the pairing lemma, section 3 of the paper: the
block construction on a conference matrix tensored with `HL` and on repeated
copies of `HR`, with column labels chosen by colour. -/
open Matrix
open scoped Kronecker
namespace Young

/-- A row at position `i` of group `g`, in either half, sees every label of
the other groups and the points `perms g k i` of its own group. -/
def largeSeen {q L r d : ℕ} (perms : Fin (q+1) → Fin r → Equiv.Perm (Fin L)) :
    (LargeRow q L d ⊕ LargeRow q L d) → ((Fin (q+1) × Fin L) × F4) → Prop :=
  fun a l => (Sum.elim id id a).1.1 ≠ l.1.1 ∨
    ∃ k, perms (Sum.elim id id a).1.1 k (Sum.elim id id a).1.2 = l.1.2

namespace LargePattern

variable {q L r d m : ℕ}

/-- The conference matrix tensored with a block matrix. -/
noncomputable def left (C : Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
    (P : Fin L → Fin L → Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin (q+1) × Fin L) :
    Matrix (Fin 4) (Fin 4) ℝ := C a.1 b.1 • P a.2 b.2

/-- Diagonal copies of a block matrix. -/
noncomputable def right (e : Fin d ≃ Fin m × Fin r)
    (K : Fin r → Fin r → Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin d) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) (e i).1 (e j).1 • K (e i).2 (e j).2

theorem leftGram (C : Conference (Fin (q+1)) q)
    {P : Fin L → Fin L → Matrix (Fin 4) (Fin 4) ℝ} (hp : BlockHadamard P) :
    flatten (left C.mat P) * (flatten (left C.mat P))ᵀ = (q*(4*L) : ℝ) • 1 := by
  let f := Equiv.prodAssoc (Fin (q+1)) (Fin L) (Fin 4)
  have flat : flatten (left C.mat P) = (C.mat ⊗ₖ flatten P).submatrix f f := rfl
  have gc : C.mat * C.matᵀ = (q : ℝ) • 1 := by
    ext i j
    simp [Matrix.mul_apply, C.gram, Matrix.one_apply]
  rw [flat, transpose_submatrix, submatrix_mul_equiv, ← kroneckerMap_transpose,
    ← mul_kronecker_mul, gc, hp.gram, smul_kronecker, kronecker_smul, one_kronecker_one,
    smul_smul, submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]

theorem rightGram (e : Fin d ≃ Fin m × Fin r)
    {K : Fin r → Fin r → Matrix (Fin 4) (Fin 4) ℝ} (hk : BlockHadamard K) :
    flatten (right e K) * (flatten (right e K))ᵀ = (4*r : ℝ) • 1 := by
  let f : Fin d × Fin 4 ≃ Fin m × Fin r × Fin 4 :=
    (e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have flat : flatten (right e K) =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ flatten K).submatrix f f := rfl
  rw [flat, transpose_submatrix, submatrix_mul_equiv, ← kroneckerMap_transpose,
    ← mul_kronecker_mul, transpose_one, mul_one, hk.gram, kronecker_smul, one_kronecker_one,
    submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]

theorem sq_one {x : ℝ} (h : x ∈ unitary ℝ) : x^2 = 1 := by
  simpa [pow_two] using h.1

theorem left_sq (C : Conference (Fin (q+1)) q)
    {P : Fin L → Fin L → Matrix (Fin 4) (Fin 4) ℝ} (hp : BlockHadamard P)
    (a b : LargeRow q L d) :
    (liftLeft (left C.mat P) a b)^2 =
      if a.2.1 = b.2.1 ∧ a.1.1 ≠ b.1.1 then 1 else 0 := by
  by_cases h : a.2.1 = b.2.1 <;> by_cases g : a.1.1 = b.1.1 <;>
    simp [liftLeft, left, h, g, C.diag, mul_pow, sq_one (hp.unit _ _ _ _)]
  exact sq_eq_one_iff.mp (sq_one (C.sign _ _ g))

theorem right_sq (e : Fin d ≃ Fin m × Fin r)
    {K : Fin r → Fin r → Matrix (Fin 4) (Fin 4) ℝ} (hk : BlockHadamard K)
    (a b : LargeRow q L d) :
    (liftRight (right e K) a b)^2 =
      if a.1 = b.1 ∧ (e a.2.1).1 = (e b.2.1).1 then 1 else 0 := by
  by_cases h : a.1 = b.1 <;> by_cases g : (e a.2.1).1 = (e b.2.1).1 <;>
    simp [liftRight, right, h, g, Matrix.one_apply, sq_one (hk.unit _ _ _ _)]

theorem zero_or_unit {x : ℝ} {p : Prop} [Decidable p] (h : x^2 = if p then 1 else 0) :
    x = 0 ∨ x ∈ unitary ℝ := by
  split at h
  · right
    constructor <;> simpa [pow_two] using h
  · left
    simpa using h

/-- The label of a column, whose colour selects the bijection. -/
def label (e : Fin d ≃ Fin m × Fin r) (perms : Fin (q+1) → Fin r → Equiv.Perm (Fin L))
    (b : LargeRow q L d) : (Fin (q+1) × Fin L) × F4 :=
  ((b.1.1, perms b.1.1 (e b.2.1).2 b.1.2), b.2.2)

theorem left_count (e : Fin d ≃ Fin m × Fin r)
    (perms : Fin (q+1) → Fin r → Equiv.Perm (Fin L)) (a : LargeRow q L d)
    (l : (Fin (q+1) × Fin L) × F4) :
    ∑ b : LargeRow q L d, (if label e perms b = l then
      (if a.2.1 = b.2.1 ∧ a.1.1 ≠ b.1.1 then (1 : ℝ) else 0) else 0) =
      if a.1.1 ≠ l.1.1 then 1 else 0 := by
  obtain ⟨⟨G,x⟩,u⟩ := l
  let b₀ : LargeRow q L d := ((G, (perms G (e a.2.1).2).symm x), a.2.1, u)
  rw [Finset.sum_eq_single b₀]
  · simp [b₀, label]
  · rintro ⟨⟨g,z⟩,i,h⟩ - ne
    rw [ite_eq_right_iff]
    intro hl
    rw [if_neg]
    rintro ⟨hi,-⟩
    apply ne
    simp only [label, Prod.mk.injEq] at hl hi
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hl
    subst hi
    simp [b₀]
  · simp

theorem right_count (e : Fin d ≃ Fin m × Fin r)
    (perms : Fin (q+1) → Fin r → Equiv.Perm (Fin L))
    (inj : ∀ g i, Function.Injective (fun k => perms g k i)) (a : LargeRow q L d)
    (l : (Fin (q+1) × Fin L) × F4) [Decidable (∃ k, perms a.1.1 k a.1.2 = l.1.2)] :
    ∑ b : LargeRow q L d, (if label e perms b = l then
      (if a.1 = b.1 ∧ (e a.2.1).1 = (e b.2.1).1 then (1 : ℝ) else 0) else 0) =
      if a.1.1 = l.1.1 ∧ ∃ k, perms a.1.1 k a.1.2 = l.1.2 then 1 else 0 := by
  obtain ⟨⟨G,x⟩,u⟩ := l
  obtain ⟨⟨g,z⟩,i,h⟩ := a
  split
  · rename_i hs
    obtain ⟨rfl,k,rfl⟩ := hs
    let b₀ : LargeRow q L d := ((g,z), e.symm ((e i).1,k), u)
    rw [Finset.sum_eq_single b₀]
    · simp [b₀, label]
    · rintro ⟨⟨g',z'⟩,j,h'⟩ - ne
      rw [ite_eq_right_iff]
      intro hl
      rw [if_neg]
      rintro ⟨hz,hj⟩
      apply ne
      simp only [label, Prod.mk.injEq] at hl hz hj
      obtain ⟨rfl,rfl⟩ := hz
      obtain ⟨⟨-,hk⟩,rfl⟩ := hl
      have hk : (e j).2 = k := inj _ _ hk
      simp [b₀, hj, ← hk]
    · simp
  · rename_i hs
    apply Finset.sum_eq_zero
    rintro ⟨⟨g',z'⟩,j,h'⟩ -
    rw [ite_eq_right_iff]
    intro hl
    rw [if_neg]
    rintro ⟨hz,-⟩
    simp only [label, Prod.mk.injEq] at hl hz
    obtain ⟨rfl,rfl⟩ := hz
    exact hs ⟨hl.1.1, _, hl.1.2⟩

end LargePattern

open LargePattern in
/-- The larger matrix of the pairing lemma has weight `4*(q*L+r)` and the
incidences `largeSeen`. -/
theorem largePattern {q L r d : ℕ} (hq : q.Prime) (ho : Odd q) (hL : 0 < L) (hr : 0 < r)
    (_hd : 0 < d) (hrd : r ∣ d)
    {HL : Fin L → Fin L → Matrix (Fin 4) (Fin 4) ℝ}
    {HR : Fin r → Fin r → Matrix (Fin 4) (Fin 4) ℝ}
    (hl : BlockHadamard HL) (hR : BlockHadamard HR) (comm : BlocksCommute HL HR)
    (perms : Fin (q+1) → Fin r → Equiv.Perm (Fin L))
    (inj : ∀ g i, Function.Injective (fun k => perms g k i)) :
    Pattern (4*(q*L+r)) (largeSeen (d := d) perms) := by
  classical
  obtain ⟨m,hm⟩ := hrd
  let e : Fin d ≃ Fin m × Fin r :=
    (finCongr (hm.trans (Nat.mul_comm r m))).trans finProdFinEquiv.symm
  obtain ⟨C⟩ := primeConference hq ho (Fin (q+1)) (Fintype.card_fin _)
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have L0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have r0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have ls := left_sq (d := d) C hl
  have rs := right_sq (q := q) (L := L) e hR
  have ls' (a b : LargeRow q L d) : (liftLeft (left C.mat HL) b a)^2 =
      if a.2.1 = b.2.1 ∧ a.1.1 ≠ b.1.1 then 1 else 0 := by
    rw [ls]
    exact if_congr (and_congr eq_comm ne_comm) rfl rfl
  have rs' (a b : LargeRow q L d) : (liftRight (right e HR) b a)^2 =
      if a.1 = b.1 ∧ (e a.2.1).1 = (e b.2.1).1 then 1 else 0 := by
    rw [rs]
    exact if_congr (and_congr eq_comm eq_comm) rfl rfl
  refine ⟨block (liftLeft (left C.mat HL)) (liftRight (right e HR)),
    Sum.elim (label e perms) (label e perms), ?_, ?_, ?_⟩
  · have g := weighingGram (left C.mat HL) (right e HR) (v := q*(4*L)) (w := 4*r)
      (by positivity) (by positivity) (LargePattern.leftGram C hl)
      (LargePattern.rightGram e hR) (fun i j a b => by
        simp only [left, right, smul_mul_assoc, mul_smul_comm, comm _ _ _ _]
        rw [smul_comm])
    refine g.trans ?_
    congr 1
    push_cast
    ring
  · rintro (a|a) (b|b)
    · exact zero_or_unit (ls a b)
    · exact zero_or_unit (rs a b)
    · exact zero_or_unit (rs b a)
    · exact zero_or_unit ((neg_sq _).trans (ls b a))
  · have total (a : LargeRow q L d) (l : (Fin (q+1) × Fin L) × F4) :
        ((if a.1.1 ≠ l.1.1 then 1 else 0) +
          if a.1.1 = l.1.1 ∧ ∃ k, perms a.1.1 k a.1.2 = l.1.2 then 1 else 0 : ℝ) =
        if a.1.1 ≠ l.1.1 ∨ ∃ k, perms a.1.1 k a.1.2 = l.1.2 then 1 else 0 := by
      by_cases h : a.1.1 = l.1.1 <;> simp [h]
    rintro (a|a) l
    · trans (if a.1.1 ≠ l.1.1 ∨ ∃ k, perms a.1.1 k a.1.2 = l.1.2 then (1 : ℝ) else 0)
      · rw [← total, ← left_count e perms a l, ← right_count e perms inj a l,
          Fintype.sum_sum_type]
        simp only [block, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Sum.elim_inl,
          Sum.elim_inr, ls, rs]
      · simp only [largeSeen, Sum.elim_inl, id]
        congr
    · trans (if a.1.1 ≠ l.1.1 ∨ ∃ k, perms a.1.1 k a.1.2 = l.1.2 then (1 : ℝ) else 0)
      · rw [← total, ← left_count e perms a l, ← right_count e perms inj a l,
          Fintype.sum_sum_type, add_comm]
        simp only [block, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl,
          Sum.elim_inr, transpose_apply, Matrix.neg_apply, neg_sq, ls', rs']
      · simp only [largeSeen, Sum.elim_inr, id]
        congr

end Young
