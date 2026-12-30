import WholeLines.DoubleMass

/-! Signed four-cycle sums of the centered pair Gram. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]

abbrev CycleIndex (I : Type*) [Fintype I] [LinearOrder I] :=
  (PairIndex I × PairIndex I) × (PairIndex I × PairIndex I)

def overlap (A B : PairIndex I) : ℕ := (pairLabels A ∩ pairLabels B).card

theorem overlap_le_two (A B : PairIndex I) : overlap A B ≤ 2 := by
  simpa [overlap] using
    card_le_card (inter_subset_left : pairLabels A ∩ pairLabels B ⊆ pairLabels A)

@[simp]
theorem overlap_self (A : PairIndex I) : overlap A A = 2 := by simp [overlap]

theorem overlap_eq_two_iff (A B : PairIndex I) : overlap A B = 2 ↔ A = B := by
  constructor
  · intro h
    have ha := eq_of_subset_of_card_le
      (inter_subset_left : pairLabels A ∩ pairLabels B ⊆ pairLabels A) (by simpa [overlap] using h.ge)
    have hb := eq_of_subset_of_card_le
      (inter_subset_right : pairLabels A ∩ pairLabels B ⊆ pairLabels B) (by simpa [overlap] using h.ge)
    exact pair_labels_injective (ha.symm.trans hb)
  · rintro rfl
    exact overlap_self A

theorem overlap_eq_zero_iff (A B : PairIndex I) :
    overlap A B = 0 ↔ Disjoint (pairLabels A) (pairLabels B) := by
  simp [overlap, disjoint_iff_inter_eq_empty]

def cycleWeight (H : Matrix I I ℚ) (j : CycleIndex I) : ℚ :=
  cycle (centeredGram H) j.1.1 j.1.2 j.2.1 j.2.2

def cycleLabels (j : CycleIndex I) : Finset I :=
  (pairLabels j.1.1 ∪ pairLabels j.1.2) ∪ (pairLabels j.2.1 ∪ pairLabels j.2.2)

def cycleClass (H : Matrix I I ℚ) (u v : ℕ) : ℚ :=
  ∑ j : CycleIndex I,
    if overlap j.1.1 j.1.2 = u ∧ overlap j.2.1 j.2.2 = v then cycleWeight H j else 0

theorem cycle_weight_swap (H : Matrix I I ℚ) (j : CycleIndex I) :
    cycleWeight H j.swap = cycleWeight H j := by
  rcases j with ⟨⟨A,B⟩,⟨X,Y⟩⟩
  simp only [cycleWeight, Prod.swap, cycle]
  rw [centered_gram_symm H X A, centered_gram_symm H Y A,
    centered_gram_symm H X B, centered_gram_symm H Y B]
  ring

theorem cycle_class_swap (H : Matrix I I ℚ) (u v : ℕ) :
    cycleClass H u v = cycleClass H v u := by
  classical
  unfold cycleClass
  rw [← (Equiv.prodComm (PairIndex I × PairIndex I) (PairIndex I × PairIndex I)).sum_comp]
  apply sum_congr rfl
  intro j _
  simp [cycle_weight_swap, and_comm]

variable {H : Matrix I I ℚ}

theorem cycle_labels_card (h : ButsonTowers.IsHadamard H) (j : CycleIndex I)
    (hw : cycleWeight H j ≠ 0) :
    (cycleLabels j).card = 8 - overlap j.1.1 j.1.2 - overlap j.2.1 j.2.2 := by
  rcases j with ⟨⟨A,B⟩,⟨X,Y⟩⟩
  change centeredGram H A X * centeredGram H B X *
    centeredGram H A Y * centeredGram H B Y ≠ 0 at hw
  have hd : Disjoint (pairLabels A ∪ pairLabels B) (pairLabels X ∪ pairLabels Y) := by
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨centered_gram_disjoint_of_ne_zero h (by aesop), centered_gram_disjoint_of_ne_zero h (by aesop)⟩,
      ⟨centered_gram_disjoint_of_ne_zero h (by aesop), centered_gram_disjoint_of_ne_zero h (by aesop)⟩⟩
  change ((pairLabels A ∪ pairLabels B) ∪ (pairLabels X ∪ pairLabels Y)).card = _
  rw [card_union_of_disjoint hd, card_union, card_union]
  simp only [pair_labels_card]
  change 4 - overlap A B + (4 - overlap X Y) = _
  have ha := overlap_le_two A B
  have hx := overlap_le_two X Y
  omega

theorem cycle_sum_middle (H : Matrix I I ℚ) (A B : PairIndex I) :
    (∑ X : PairIndex I, ∑ Y : PairIndex I, cycleWeight H ((A,B),(X,Y))) =
      ((centeredGram H * centeredGram H) A B)^2 := by
  unfold cycleWeight cycle
  simp only [Matrix.mul_apply, pow_two, sum_mul_sum, ← centered_gram_symm H B]
  simp only [mul_assoc]

theorem cycle_band_split (H : Matrix I I ℚ) (u : ℕ) :
    (∑ j : CycleIndex I, if overlap j.1.1 j.1.2 = u then cycleWeight H j else 0) =
      cycleClass H u 0 + cycleClass H u 1 + cycleClass H u 2 := by
  simp only [cycleClass, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hj := overlap_le_two j.2.1 j.2.2
  rcases (show overlap j.2.1 j.2.2 = 0 ∨ overlap j.2.1 j.2.2 = 1 ∨
      overlap j.2.1 j.2.2 = 2 from by omega) with e | e | e <;>
    by_cases he : overlap j.1.1 j.1.2 = u <;> simp [e, he]

theorem cycle_shared_band_zero (h : ButsonTowers.IsHadamard H) :
    cycleClass H 1 0 + cycleClass H 1 1 + cycleClass H 1 2 = 0 := by
  rw [← cycle_band_split]
  simp only [Fintype.sum_prod_type]
  repeat' apply sum_eq_zero
  intro A _
  apply sum_eq_zero
  intro B _
  by_cases hAB : overlap A B = 1
  · simp only [hAB, ite_true]
    rw [cycle_sum_middle]
    have hs : (pairLabels A ∩ pairLabels B).Nonempty := card_pos.mp (by change 0 < overlap A B; omega)
    obtain ⟨v, hv⟩ := hs
    have hne : A ≠ B := by
      intro e
      subst B
      simp at hAB
    have he := congrArg (fun M : Matrix (PairIndex I) (PairIndex I) ℚ => M A B)
      (centered_pair_gram_square H h)
    change (centeredGram H * centeredGram H) A B =
      (((order I / 2 - 2) • centeredGram H) + (order I / 2 - 1) •
        (1 : Matrix (PairIndex I) (PairIndex I) ℚ)) A B at he
    simp [he, Matrix.smul_apply, hne,
      centered_gram_zero_of_shared h (mem_inter.mp hv).1 (mem_inter.mp hv).2]
  · simp [hAB]

theorem cycle_class_shared_repeat (h : ButsonTowers.IsHadamard H) :
    0 ≤ cycleClass H 1 2 ∧ cycleClass H 1 2 ≤ (order I)^3 := by
  rw [cycle_class_swap]
  have he : cycleClass H 2 1 =
      ∑ A : PairIndex I, ∑ X : PairIndex I, ∑ Y : PairIndex I,
        if overlap X Y = 1 then centeredGram H A X ^ 2 * centeredGram H A Y ^ 2 else 0 := by
    unfold cycleClass
    simp only [Fintype.sum_prod_type, overlap_eq_two_iff]
    apply sum_congr rfl
    intro A _
    have hpush (B X Y : PairIndex I) :
        (if A = B ∧ overlap X Y = 1 then cycleWeight H ((A,B),(X,Y)) else 0) =
          if A = B then
            (if overlap X Y = 1 then centeredGram H A X ^ 2 * centeredGram H A Y ^ 2 else 0)
          else 0 := by
      by_cases hab : A = B
      · subst B
        simp [cycleWeight, cycle, pow_two, mul_assoc]
      · simp [hab]
    simp_rw [hpush]
    have hmove (B : PairIndex I) :
        (∑ X : PairIndex I, ∑ Y : PairIndex I, if A = B then
          (if overlap X Y = 1 then centeredGram H A X ^ 2 * centeredGram H A Y ^ 2 else 0)
          else 0) =
        if A = B then
          (∑ X : PairIndex I, ∑ Y : PairIndex I, if overlap X Y = 1 then
            centeredGram H A X ^ 2 * centeredGram H A Y ^ 2 else 0)
        else 0 := by by_cases he : A = B <;> simp [he]
    simp_rw [hmove]
    simp only [sum_ite_eq, mem_univ, ite_true]
  rw [he]
  constructor
  · apply sum_nonneg
    intro A _
    apply sum_nonneg
    intro X _
    apply sum_nonneg
    intro Y _
    split_ifs <;> positivity
  · refine le_trans ?_ (full_overlapping_double_mass_le h)
    simp only [sum_filter]
    apply sum_le_sum
    intro A _
    apply sum_le_sum
    intro X _
    apply sum_le_sum
    intro Y _
    by_cases hxy : overlap X Y = 1
    · have hd : ¬ Disjoint (pairLabels X) (pairLabels Y) := by
        rw [← overlap_eq_zero_iff, hxy]
        decide
      simp [hxy, hd]
    · simp only [hxy, ite_false]
      split_ifs <;> positivity

private theorem cycle_trace_bound (n c : ℚ) (hn : 1 ≤ n)
    (hc₀ : 0 ≤ c) (hc : c ≤ n^2) :
    c * ((n / 2 - 2)^2 * (n / 2 - 1) + (n / 2 - 1)^2) ≤ 5 * n^5 := by
  let a := n / 2 - 2
  let b := n / 2 - 1
  have ha : a^2 ≤ 4 * n^2 := by dsimp only [a]; nlinarith only [sq_nonneg (n-1), hn]
  have hb : b^2 ≤ n^2 := by dsimp only [b]; nlinarith only [sq_nonneg (n-1), hn]
  have hp : 0 ≤ n := by linarith only [hn]
  have hbound : a^2 * b + b^2 ≤ 5 * n^3 := by
    calc
      _ ≤ a^2 * n + n^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (by dsimp only [b]; linarith only [hn]) (sq_nonneg a)) hb
      _ ≤ 4 * n^2 * n + n^2 := by
        have hm : a^2 * n ≤ (4 * n^2) * n := mul_le_mul_of_nonneg_right ha hp
        exact add_le_add hm (le_refl (n^2))
      _ ≤ 5 * n^3 := by nlinarith only [mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hn)]
  calc
    _ ≤ c * (5 * n^3) := mul_le_mul_of_nonneg_left hbound hc₀
    _ ≤ n^2 * (5 * n^3) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem full_cycle_sum_le (h : ButsonTowers.IsHadamard H) :
    0 ≤ (∑ j : CycleIndex I, cycleWeight H j) ∧
      (∑ j : CycleIndex I, cycleWeight H j) ≤ 5 * (order I)^5 := by
  let W := centeredGram H
  let n := order I
  let a := n / 2 - 2
  let b := n / 2 - 1
  have he : (∑ j : CycleIndex I, cycleWeight H j) = ∑ A, ∑ B, ((W * W) A B)^2 := by
    simp only [Fintype.sum_prod_type, cycle_sum_middle, W]
  rw [he]
  constructor
  · exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  · have hw : W * W = a • W + b • 1 := centered_pair_gram_square H h
    have hs (A B : PairIndex I) : ((W * W) A B)^2 =
        a^2 * (W A B)^2 + if A = B then b^2 else 0 := by
      by_cases hab : A = B
      · subst B
        simp [hw, W, Matrix.smul_apply, centered_gram_diag h]
      · simp [hw, hab, Matrix.smul_apply]
        ring
    have hmass (A : PairIndex I) : ∑ B, W A B ^ 2 = b := centered_row_mass h A
    simp_rw [hs, sum_add_distrib, ← mul_sum, hmass, sum_ite_eq,
      mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_left_comm (a^2), ← mul_add]
    have hn : (1 : ℚ) ≤ order I := by
      exact_mod_cast (show 1 ≤ Fintype.card I from h.1)
    have hc := pair_index_card_bound (I := I)
    have hc' : (Fintype.card (PairIndex I) : ℚ) ≤ (order I)^2 :=
      hc.trans (by linarith only [sq_nonneg (order I)])
    exact cycle_trace_bound _ _ hn (Nat.cast_nonneg _) hc'

end WholeLines
