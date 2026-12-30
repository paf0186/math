import WholeLines.SampledFrame

/-! Mean and pointwise remainder bounds for the products of squared entries. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem pair_index_card_bound :
    (Fintype.card (PairIndex I) : ℚ) ≤ (order I)^2 / 2 := by
  rw [pair_index_card]
  have hc := Nat.two_mul_choose_two (Fintype.card I)
  rcases Nat.eq_zero_or_pos (Fintype.card I) with hn | hn
  · simp [hn, order]
  · have he : (2 : ℚ) * ((Fintype.card I).choose 2 : ℚ) =
        order I * (order I - 1) := by
      have he' : (2 : ℚ) * ((Fintype.card I).choose 2 : ℚ) =
          order I * ((Fintype.card I - 1 : ℕ) : ℚ) := by exact_mod_cast hc
      rw [Nat.cast_sub (show 1 ≤ Fintype.card I by omega)] at he'
      exact he'
    nlinarith [show (0 : ℚ) ≤ order I by positivity]

theorem pair_union_card {A B : PairIndex I} (hne : A ≠ B) :
    (pairLabels A ∪ pairLabels B).card = if Disjoint (pairLabels A) (pairLabels B) then 4 else 3 := by
  split_ifs with hd
  · simp [card_union_of_disjoint hd]
  · have hc := card_union_add_card_inter (pairLabels A) (pairLabels B)
    have hi : (pairLabels A ∩ pairLabels B).card ≤ 2 := by
      simpa using card_le_card (inter_subset_left : pairLabels A ∩ pairLabels B ⊆ pairLabels A)
    have hl : 0 < (pairLabels A ∩ pairLabels B).card := by
      rw [card_pos, ← not_disjoint_iff_nonempty_inter]
      exact hd
    have hne' : (pairLabels A ∩ pairLabels B).card ≠ 2 := by
      intro he
      have ha := eq_of_subset_of_card_le
        (inter_subset_left : pairLabels A ∩ pairLabels B ⊆ pairLabels A) (by simp [he])
      have hb := eq_of_subset_of_card_le
        (inter_subset_right : pairLabels A ∩ pairLabels B ⊆ pairLabels B) (by simp [he])
      exact hne (pair_labels_injective (ha.symm.trans hb))
    simp only [pair_labels_card] at hc
    omega

variable {H : Matrix I I ℚ}

/-- The sum of squared entries in the row A whose other pair meets B. -/
theorem centered_meeting_mass_le (h : ButsonTowers.IsHadamard H) (A B : PairIndex I) :
    (∑ L ∈ univ.filter (fun L : PairIndex I => ¬ Disjoint (pairLabels B) (pairLabels L)),
      centeredGram H A L ^ 2) ≤ 2 := by
  rw [sum_filter]
  calc
    _ ≤ ∑ L : PairIndex I, (
      (if B.val.1 ∈ pairLabels L then centeredGram H A L ^ 2 else 0) +
      (if B.val.2 ∈ pairLabels L then centeredGram H A L ^ 2 else 0)) := by
      apply sum_le_sum
      intro L _
      rw [show pairLabels B = {B.val.1, B.val.2} from rfl]
      simp only [disjoint_insert_left, disjoint_singleton_left, not_and_or, not_not]
      split_ifs <;> simp_all [sq_nonneg]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      linarith [centered_star_mass_le h A B.val.1, centered_star_mass_le h A B.val.2]

theorem full_double_mass_le (h : ButsonTowers.IsHadamard H) :
    (∑ A : PairIndex I, ∑ B : PairIndex I, ∑ L : PairIndex I,
      centeredGram H A B ^ 2 * centeredGram H A L ^ 2) ≤ (order I)^4 := by
  simp_rw [← mul_sum, centered_row_mass h, ← sum_mul, centered_row_mass h]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hβ : (order I / 2 - 1)^2 ≤ (order I)^2 := by
    have hn : (1 : ℚ) ≤ order I := by exact_mod_cast (show 1 ≤ Fintype.card I from h.1)
    nlinarith
  have hn : 0 ≤ order I := by positivity
  have hc := pair_index_card_bound (I := I)
  calc
    _ = (Fintype.card (PairIndex I) : ℚ) * (order I / 2 - 1)^2 := by ring
    _ ≤ (order I)^2 * (order I)^2 := by
      exact mul_le_mul (by linarith [sq_nonneg (order I)] : _ ≤ (order I)^2) hβ
        (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem full_overlapping_double_mass_le (h : ButsonTowers.IsHadamard H) :
    (∑ A : PairIndex I, ∑ B : PairIndex I,
      ∑ L ∈ univ.filter (fun L : PairIndex I => ¬ Disjoint (pairLabels B) (pairLabels L)),
        centeredGram H A B ^ 2 * centeredGram H A L ^ 2) ≤ (order I)^3 := by
  calc
    _ ≤ ∑ A : PairIndex I, ∑ B : PairIndex I, centeredGram H A B ^ 2 * 2 := by
      apply sum_le_sum
      intro A _
      apply sum_le_sum
      intro B _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (centered_meeting_mass_le h A B) (sq_nonneg _)
    _ = (Fintype.card (PairIndex I) : ℚ) * ((order I / 2 - 1) * 2) := by
      simp_rw [← sum_mul, centered_row_mass h, sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ (order I)^2 * order I := by
      have hc : (Fintype.card (PairIndex I) : ℚ) ≤ (order I)^2 := by
        linarith [pair_index_card_bound (I := I), sq_nonneg (order I)]
      have hn : 0 ≤ order I := by positivity
      calc
        _ ≤ (Fintype.card (PairIndex I) : ℚ) * order I :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hn
    _ = _ := by ring

def sampledDoubleMass (H : Matrix I I ℚ) (R : Finset I) : ℚ :=
  ∑ A ∈ sampledPairs R, ∑ B ∈ sampledPairs R, ∑ L ∈ sampledPairs R,
    if B = L then 0 else centeredGram H A B ^ 2 * centeredGram H A L ^ 2

theorem sampled_double_mass_nonneg (H : Matrix I I ℚ) (R : Finset I) :
    0 ≤ sampledDoubleMass H R := by
  apply sum_nonneg
  intro A _
  apply sum_nonneg
  intro B _
  apply sum_nonneg
  intro L _
  split_ifs <;> positivity

theorem sampled_double_mass_mean_le (h : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) :
    let p : ℚ := r / order I
    subsetMean r (sampledDoubleMass H) ≤ (order I)^3 * p^5 + (order I)^4 * p^6 := by
  classical
  dsimp only
  let P := PairIndex I
  let W := centeredGram H
  let lab (j : P × P × P) := pairLabels j.1 ∪ (pairLabels j.2.1 ∪ pairLabels j.2.2)
  let w (j : P × P × P) := if j.2.1 = j.2.2 then 0 else W j.1 j.2.1 ^ 2 * W j.1 j.2.2 ^ 2
  let p : ℚ := r / order I
  have hp : 0 ≤ p := by positivity
  have he (R : Finset I) : sampledDoubleMass H R =
      ∑ j : P × P × P, if lab j ⊆ R then w j else 0 := by
    unfold sampledDoubleMass
    simp only [Fintype.sum_prod_type, sampledPairs, sum_filter, lab, union_subset_iff, w, W]
    apply sum_congr rfl
    intro A _
    by_cases ha : pairLabels A ⊆ R
    · simp only [ha, ite_true, true_and]
      apply sum_congr rfl
      intro B _
      by_cases hb : pairLabels B ⊆ R <;> simp only [hb, ite_true, ite_false, true_and, false_and, sum_const_zero]; rfl
    · simp only [ha, ite_false, false_and, sum_const_zero]
  rw [show sampledDoubleMass H = fun R => _ from funext he, subset_mean_sum univ r hr]
  change _ ≤ (order I)^3 * p^5 + (order I)^4 * p^6
  have hterm (j : P × P × P) :
      inclusion (Fintype.card I) r (lab j).card * w j ≤
        p^5 * (if Disjoint (pairLabels j.2.1) (pairLabels j.2.2) then 0
          else W j.1 j.2.1 ^ 2 * W j.1 j.2.2 ^ 2) +
        p^6 * (W j.1 j.2.1 ^ 2 * W j.1 j.2.2 ^ 2) := by
    rcases j with ⟨A,B,L⟩
    by_cases hw : w (A,B,L) = 0
    · rw [hw, mul_zero]
      positivity
    have hbl : B ≠ L := by
      intro he
      exact hw (by simp [w, he])
    have ha : Disjoint (pairLabels A) (pairLabels B) := by
      apply centered_gram_disjoint_of_ne_zero h
      intro hz
      exact hw (by simp [w, W, hz])
    have hb : Disjoint (pairLabels A) (pairLabels L) := by
      apply centered_gram_disjoint_of_ne_zero h
      intro hz
      exact hw (by simp [w, W, hz])
    have hcard : (lab (A,B,L)).card =
        if Disjoint (pairLabels B) (pairLabels L) then 6 else 5 := by
      change (pairLabels A ∪ (pairLabels B ∪ pairLabels L)).card = _
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨ha,hb⟩), pair_labels_card,
        pair_union_card hbl]
      split_ifs <;> rfl
    have hle := inclusion_le_pow hr (lab (A,B,L)).card
    rw [hcard] at hle ⊢
    simp only [w, hbl, ite_false] at *
    split_ifs at hle ⊢ with hd
    · simpa using mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ W A B ^ 2 * W A L ^ 2)
    · exact (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ W A B ^ 2 * W A L ^ 2)).trans
        (le_add_of_nonneg_right (show 0 ≤ p^6 * (W A B ^ 2 * W A L ^ 2) by positivity))
  refine (sum_le_sum (fun j _ => hterm j)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h₁ : (∑ j : P × P × P, if Disjoint (pairLabels j.2.1) (pairLabels j.2.2)
      then 0 else W j.1 j.2.1 ^ 2 * W j.1 j.2.2 ^ 2) ≤ (order I)^3 := by
    simpa only [Fintype.sum_prod_type, sum_filter, not_not, ite_not, W] using
      full_overlapping_double_mass_le h
  have h₂ : (∑ j : P × P × P, W j.1 j.2.1 ^ 2 * W j.1 j.2.2 ^ 2) ≤ (order I)^4 := by
    simpa only [Fintype.sum_prod_type, W] using full_double_mass_le h
  rw [mul_comm ((order I)^3), mul_comm ((order I)^4)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hp _))
    (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hp _))

/-- Zero is included so that an empty sampled matrix has zero row maximum. -/
def sampledRowMax (H : Matrix I I ℚ) (R : Finset I) (A : PairIndex I) : ℚ :=
  (insert 0 ((sampledPairs R).image (fun B => centeredGram H A B ^ 2))).max'
    (insert_nonempty _ _)

theorem sampled_remainder_sq_le (H : Matrix I I ℚ) (R : Finset I)
    {A : PairIndex I} (hA : A ∈ sampledPairs R) :
    ((∑ B ∈ sampledPairs R, centeredGram H A B ^ 2) - sampledRowMax H R A)^2 ≤
      sampledDoubleMass H R := by
  classical
  let S := sampledPairs R
  let q (B : PairIndex I) := centeredGram H A B ^ 2
  let m := sampledRowMax H R A
  have hq (j : PairIndex I) (hj : j ∈ S) : 0 ≤ q j ∧ q j ≤ m :=
    ⟨sq_nonneg _, le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hj))⟩
  have hm₀ : 0 ≤ m := le_max' _ _ (mem_insert_self _ _)
  have hm₁ : m ≤ ∑ j ∈ S, q j := by
    have hm := max'_mem (insert 0 (S.image q)) (insert_nonempty _ _)
    rcases mem_insert.mp hm with hm | hm
    · change m ≤ _
      rw [show m = 0 from hm]
      exact sum_nonneg fun j _ => sq_nonneg _
    · obtain ⟨j, hj, he⟩ := mem_image.mp hm
      change m ≤ _
      rw [← show q j = m from he]
      exact single_le_sum (fun j _ => sq_nonneg _) hj
  have hsplit : (∑ j ∈ S, q j)^2 - (∑ j ∈ S, q j ^ 2) =
      ∑ j ∈ S, ∑ k ∈ S, if j = k then 0 else q j * q k := by
    rw [pow_two, sum_mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have hdecomp : (∑ k ∈ S, if j = k then q j * q k else 0) = q j ^ 2 := by
      simp [hj, pow_two]
    rw [← hdecomp, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp
  change ((∑ j ∈ S, q j) - m)^2 ≤ _
  refine (row_remainder_sq S q m hq ⟨hm₀, hm₁⟩).trans ?_
  rw [hsplit]
  unfold sampledDoubleMass
  refine single_le_sum (f := fun B =>
    ∑ L ∈ S, ∑ M ∈ S, if L = M then 0 else centeredGram H B L ^ 2 * centeredGram H B M ^ 2)
    (fun B _ => sum_nonneg (fun L _ => sum_nonneg (fun M _ => by split_ifs <;> positivity))) hA

def sampledOffdiagSq (H : Matrix I I ℚ) (R : Finset I) : ℚ :=
  ∑ A ∈ sampledPairs R, ∑ B ∈ sampledPairs R, if A = B then 0 else
    (∑ X ∈ sampledPairs R, centeredGram H A X * centeredGram H X B)^2

end WholeLines
