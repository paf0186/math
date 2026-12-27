import Young.Pattern
import Young.Inputs

/-! The two smaller matrices of the pairing lemma in section 3 of the paper. -/
open Matrix
namespace Young

/-- Top rows see every left label and the listed right labels. Bottom rows
see every right label and the listed left labels. -/
def smallSeen {a c d : ℕ} (perms : Fin c → Equiv.Perm (Fin a)) :
    (SmallRow a d ⊕ SmallRow a d) → ((Fin a ⊕ Fin a) × F4) → Prop
  | .inl _, (.inl _, _) => True
  | .inl i, (.inr x, _) => ∃ k, perms k i.1 = x
  | .inr i, (.inl x, _) => ∃ k, perms k i.1 = x
  | .inr _, (.inr _, _) => True

namespace SmallPattern
variable {a c d m : ℕ}

/-- `m` diagonal copies of `K`. -/
noncomputable def copies (e : Fin d ≃ Fin m × Fin c)
    (K : Fin c → Fin c → Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin d) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  if (e i).1 = (e j).1 then K (e i).2 (e j).2 else 0

theorem copiesGram (e : Fin d ≃ Fin m × Fin c)
    {K : Fin c → Fin c → Matrix (Fin 4) (Fin 4) ℝ} {w : ℝ}
    (h : flatten K * (flatten K)ᵀ = w • 1) :
    flatten (copies e K) * (flatten (copies e K))ᵀ = w • 1 := by
  let f : Fin d × Fin 4 ≃ Fin m × Fin c × Fin 4 :=
    (e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have flat : flatten (copies e K) = (liftRight (ι := Fin m) K).submatrix f f := by
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases he : (e i).1 = (e j).1 <;> simp [flatten, copies, liftRight, f, he]
  rw [flat, transpose_submatrix, submatrix_mul_equiv, rightGram K h, submatrix_smul,
    Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]

/-- The label of a column, using the permutation chosen by its color. -/
def label (e : Fin d ≃ Fin m × Fin c) (perms : Fin c → Equiv.Perm (Fin a)) :
    SmallRow a d ⊕ SmallRow a d → (Fin a ⊕ Fin a) × F4
  | .inl j => (.inl (perms (e j.2.1).2 j.1), j.2.2)
  | .inr j => (.inr (perms (e j.2.1).2 j.1), j.2.2)

theorem sq {x : ℝ} (h : x ∈ unitary ℝ) : x^2 = 1 := by
  simpa [pow_two] using h.1

theorem fullSum (e : Fin d ≃ Fin m × Fin c) (perms : Fin c → Equiv.Perm (Fin a))
    (f : Fin a → F4 → ℝ) (hf : ∀ z h, f z h ^ 2 = 1) (i : Fin d) (x : Fin a) (y : F4) :
    ∑ j : SmallRow a d, (if perms (e j.2.1).2 j.1 = x ∧ j.2.2 = y then
      (if i = j.2.1 then f j.1 j.2.2 else 0)^2 else 0) = 1 := by
  rw [Finset.sum_eq_single ((perms (e i).2).symm x, i, y)]
  · simp [hf]
  · rintro ⟨z,j,h⟩ _ hn
    dsimp only
    by_cases hj : i = j
    · subst j
      rw [if_neg]
      rintro ⟨rfl,rfl⟩
      simp at hn
    · simp [hj]
  · simp

theorem listedSum (e : Fin d ≃ Fin m × Fin c) (perms : Fin c → Equiv.Perm (Fin a))
    (inj : ∀ i, Function.Injective (fun k => perms k i))
    (f : Fin c → F4 → ℝ) (hf : ∀ k h, f k h ^ 2 = 1) (z : Fin a) (s : Fin m)
    (x : Fin a) (y : F4) :
    ∑ j : SmallRow a d, (if perms (e j.2.1).2 j.1 = x ∧ j.2.2 = y then
      (if z = j.1 then (if s = (e j.2.1).1 then f (e j.2.1).2 j.2.2 else 0) else 0)^2
        else 0) = @ite ℝ (∃ k, perms k z = x) (Classical.propDecidable _) 1 0 := by
  split_ifs with hx
  · obtain ⟨k,rfl⟩ := hx
    rw [Finset.sum_eq_single (z, e.symm (s,k), y)]
    · simp [hf]
    · rintro ⟨z',j,h⟩ _ hn
      dsimp only
      by_cases hz : z = z'
      · subst z'
        by_cases hs : s = (e j).1
        · rw [if_neg]
          rintro ⟨hp,rfl⟩
          have hk : (e j).2 = k := inj z hp
          apply hn
          rw [hs, ← hk]
          simp
        · simp [hs]
      · simp [hz]
    · simp
  · apply Finset.sum_eq_zero
    rintro ⟨z',j,h⟩ _
    dsimp only
    by_cases hz : z = z'
    · subst z'
      rw [if_neg]
      exact fun hp => hx ⟨_,hp.1⟩
    · simp [hz]

end SmallPattern

open SmallPattern in
/-- The matrix `W(H_a, K_c)`, with its left and right columns labelled by the
two copies of `Fin a`. -/
theorem smallPattern {a c d : ℕ} (ha : 0 < a) (hc : 0 < c) (_hd : 0 < d) (hcd : c ∣ d)
    {Ha : Fin a → Fin a → Matrix (Fin 4) (Fin 4) ℝ}
    {Hc : Fin c → Fin c → Matrix (Fin 4) (Fin 4) ℝ}
    (hHa : BlockHadamard Ha) (hHc : BlockHadamard Hc) (comm : BlocksCommute Ha Hc)
    (perms : Fin c → Equiv.Perm (Fin a))
    (inj : ∀ i, Function.Injective (fun k => perms k i)) :
    Pattern (4*(a+c)) (smallSeen (d := d) perms) := by
  obtain ⟨m,hm⟩ := hcd
  let e : Fin d ≃ Fin m × Fin c :=
    (finCongr (hm.trans (Nat.mul_comm c m))).trans finProdFinEquiv.symm
  have pa (i j u v) := sq (hHa.unit i j u v)
  have pc (i j u v) := sq (hHc.unit i j u v)
  have entry (i j : Fin d) (u v : Fin 4) : copies e Hc i j u v =
      if (e i).1 = (e j).1 then Hc (e i).2 (e j).2 u v else 0 := by
    unfold copies
    split_ifs <;> rfl
  refine ⟨block (liftLeft Ha) (liftRight (copies e Hc)), label e perms, ?_, ?_, ?_⟩
  · have g := weighingGram Ha (copies e Hc) (v := 4*a) (w := 4*c) (by positivity)
      (by positivity) hHa.gram (copiesGram e hHc.gram) (by
        intro i j k l
        unfold copies
        split_ifs
        · exact comm _ _ _ _
        · simp)
    rw [show ((4*(a+c) : ℕ) : ℝ) = 4*a + 4*c by push_cast; ring]
    exact g
  · have neg {x : ℝ} (h : x ∈ unitary ℝ) : -x ∈ unitary ℝ := by
      constructor <;> simpa using h.1
    rintro (⟨z,i,h⟩|⟨z,i,h⟩) (⟨z',i',h'⟩|⟨z',i',h'⟩) <;>
      simp only [block, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, liftLeft, liftRight, transpose_apply, Matrix.neg_apply,
        of_apply, entry] <;>
      split_ifs <;> first | exact .inl neg_zero | exact .inl (Eq.refl 0) | right
    · exact hHa.unit _ _ _ _
    · exact hHc.unit _ _ _ _
    · exact hHc.unit _ _ _ _
    · exact neg (hHa.unit _ _ _ _)
  · rintro (⟨z,i,h⟩|⟨z,i,h⟩) ⟨x|x,y⟩ <;>
      simp only [Fintype.sum_sum_type, label, smallSeen, block, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, liftLeft, liftRight,
        transpose_apply, Matrix.neg_apply, of_apply, entry, Prod.mk.injEq, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, false_and, if_false, Finset.sum_const_zero,
        add_zero, zero_add, neg_sq]
    · refine Eq.trans ?_ (if_pos trivial).symm
      exact fullSum e perms (fun z' h' => Ha z z' h h') (fun _ _ => pa _ _ _ _) i x y
    · exact listedSum e perms inj (fun k h' => Hc (e i).2 k h h')
        (fun _ _ => pc _ _ _ _) z (e i).1 x y
    · simpa only [eq_comm] using listedSum e perms inj (fun k h' => Hc k (e i).2 h' h)
        (fun _ _ => pc _ _ _ _) z (e i).1 x y
    · refine Eq.trans ?_ (if_pos trivial).symm
      simpa only [eq_comm] using
        fullSum e perms (fun z' h' => Ha z' z h' h) (fun _ _ => pa _ _ _ _) i x y

end Young
