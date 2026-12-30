import Young.Twin
import Young.LargePattern
import Young.Half

/-! The larger matrix of the skew construction: the sum of the two lifted
summands, with a column involution that flips one bit of the label. -/
open Matrix
namespace Young

open LargePattern in
/-- The skew conference construction has weight `4*(q*L+r)`, the incidences
`largeSeen`, and equal supports on each pair of columns. -/
theorem twinLarge {q L r d : ℕ} (C : Conference (Fin (q+1)) q)
    (skew : ∀ i j, C.mat j i = -C.mat i j) (_hL : 0 < L) (_hr : 0 < r)
    (_hd : 0 < d) (hrd : r ∣ d)
    {HL : Fin L → Fin L → Matrix (Fin 4) (Fin 4) ℝ}
    {HR : Fin r → Fin r → Matrix (Fin 4) (Fin 4) ℝ}
    (hl : BlockHadamard HL) (hR : BlockHadamard HR)
    (lsym : ∀ i j, HL j i = HL i j) (rsym : ∀ i j, HR j i = HR i j)
    (symm : ∀ i j a b, (HL i j * (HR a b)ᵀ)ᵀ = HL i j * (HR a b)ᵀ)
    (perms : Fin (q+1) → Fin r → Equiv.Perm (Fin L))
    (inj : ∀ g i, Function.Injective (fun k => perms g k i)) :
    Twin (4*(q*L+r)) (fun (i : LargeRow q L d) l => largeSeen perms (.inl i) l) := by
  classical
  obtain ⟨m,hm⟩ := hrd
  let e : Fin d ≃ Fin m × Fin r :=
    (finCongr (hm.trans (Nat.mul_comm r m))).trans finProdFinEquiv.symm
  have ls := left_sq (d := d) C hl
  have rs := right_sq (q := q) (L := L) e hR
  let W : Matrix (LargeRow q L d) (LargeRow q L d) ℝ :=
    liftLeft (left C.mat HL) + liftRight (right e HR)
  have sq (a b : LargeRow q L d) : (W a b)^2 =
      (if a.2.1 = b.2.1 ∧ a.1.1 ≠ b.1.1 then 1 else 0) +
        if a.1 = b.1 ∧ (e a.2.1).1 = (e b.2.1).1 then 1 else 0 := by
    have zero : liftLeft (left C.mat HL) a b * liftRight (right e HR) a b = 0 := by
      by_cases h : a.1 = b.1
      · have := ls a b
        rw [if_neg (by simp [h])] at this
        rw [pow_eq_zero_iff two_ne_zero |>.mp this, zero_mul]
      · simp [liftRight, h]
    rw [← ls, ← rs]
    simp only [W, Matrix.add_apply]
    linear_combination 2 * zero
  refine ⟨W, label e perms, fun b => (b.1, b.2.1, flipBit b.2.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have cross := skew_lifts (left C.mat HL) (right e HR)
      (fun i j => by simp only [left, skew i.1 j.1, lsym i.2 j.2, neg_smul])
      (fun i j => by simp only [right, rsym (e i).2 (e j).2, Matrix.one_apply, eq_comm])
      (fun i j a b => by
        simp only [left, right, transpose_smul, smul_mul_assoc, mul_smul_comm, symm])
    refine (skew_sum_gram (leftGram _ (LargePattern.leftGram C hl))
      (rightGram _ (LargePattern.rightGram e hR)) cross).trans ?_
    congr 1
    push_cast
    ring
  · intro a b
    refine zero_or_unit (p := (a.2.1 = b.2.1 ∧ a.1.1 ≠ b.1.1) ∨
      (a.1 = b.1 ∧ (e a.2.1).1 = (e b.2.1).1)) ((sq a b).trans ?_)
    by_cases h : a.1 = b.1 <;> simp [h]
  · intro a l
    trans (if a.1.1 ≠ l.1.1 ∨ ∃ k, perms a.1.1 k a.1.2 = l.1.2 then (1 : ℝ) else 0)
    · have total : ((if a.1.1 ≠ l.1.1 then 1 else 0) +
          if a.1.1 = l.1.1 ∧ ∃ k, perms a.1.1 k a.1.2 = l.1.2 then 1 else 0 : ℝ) =
          if a.1.1 ≠ l.1.1 ∨ ∃ k, perms a.1.1 k a.1.2 = l.1.2 then 1 else 0 := by
        by_cases h : a.1.1 = l.1.1 <;> simp [h]
      rw [← total, ← left_count e perms a l, ← right_count e perms inj a l,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sq]
      split <;> simp
    · simp only [largeSeen, Sum.elim_inl, id]
      congr
  · intro b
    simp [flipBit_twice]
  · intro b
    rfl
  · intro a b
    rw [sq, sq]

end Young
