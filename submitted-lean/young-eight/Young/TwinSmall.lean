import Young.Twin
import Young.SmallPattern

/-! The smaller matrices of the pairing lemma, with twin columns. -/
open Matrix
namespace Young

/-- Flip one bit of the `F4` index of a column. -/
noncomputable def flipSmall {a d : ℕ} :
    SmallRow a d ⊕ SmallRow a d → SmallRow a d ⊕ SmallRow a d :=
  Sum.map (fun j => (j.1, j.2.1, flipBit j.2.2)) (fun j => (j.1, j.2.1, flipBit j.2.2))

theorem flipSmall_twice {a d : ℕ} : Function.Involutive (flipSmall (a := a) (d := d)) := by
  rintro (⟨z,i,h⟩|⟨z,i,h⟩) <;> simp [flipSmall, flipBit_twice]

open SmallPattern in
/-- `smallPattern` with its columns paired by flipping one bit of the `F4` index. -/
theorem twinSmall {a c d : ℕ} (ha : 0 < a) (hc : 0 < c) (_hd : 0 < d) (hcd : c ∣ d)
    {Ha : Fin a → Fin a → Matrix (Fin 4) (Fin 4) ℝ}
    {Hc : Fin c → Fin c → Matrix (Fin 4) (Fin 4) ℝ}
    (hHa : BlockHadamard Ha) (hHc : BlockHadamard Hc) (comm : BlocksCommute Ha Hc)
    (perms : Fin c → Equiv.Perm (Fin a))
    (inj : ∀ i, Function.Injective (fun k => perms k i)) :
    Twin (4*(a+c)) (smallSeen (d := d) perms) := by
  obtain ⟨m,hm⟩ := hcd
  let e : Fin d ≃ Fin m × Fin c :=
    (finCongr (hm.trans (Nat.mul_comm c m))).trans finProdFinEquiv.symm
  have pa (i j u v) := sq (hHa.unit i j u v)
  have pc (i j u v) := sq (hHc.unit i j u v)
  have entry (i j : Fin d) (u v : Fin 4) : copies e Hc i j u v =
      if (e i).1 = (e j).1 then Hc (e i).2 (e j).2 u v else 0 := by
    unfold copies
    split_ifs <;> rfl
  refine ⟨block (liftLeft Ha) (liftRight (copies e Hc)), label e perms, flipSmall,
    ?_, ?_, ?_, flipSmall_twice, ?_, ?_⟩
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
  · rintro (⟨z,i,h⟩|⟨z,i,h⟩) <;> rfl
  · rintro (⟨z,i,h⟩|⟨z,i,h⟩) (⟨z',i',h'⟩|⟨z',i',h'⟩) <;>
      simp only [flipSmall, Sum.map_inl, Sum.map_inr, block, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, liftLeft, liftRight,
        transpose_apply, Matrix.neg_apply, of_apply, entry, neg_sq] <;>
      split_ifs <;> simp only [pa, pc]

end Young
