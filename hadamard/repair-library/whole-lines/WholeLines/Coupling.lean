import WholeLines.Exceptional

/-! Exceptional overlaps and the total squared coupling out of their pairs. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {H : Matrix I I ℚ}

theorem exceptional_meeting_card_le (h : ButsonTowers.IsHadamard H)
    (Q : Finset I) {j : ℕ} (hj : j ≤ 3) :
    ((exceptional H).filter (fun T => j ≤ (Q ∩ T).card)).card ≤
      Q.card.choose j * (4 * (Fintype.card I)^(3-j)) := by
  classical
  let F (S : Finset I) := (exceptional H).filter (fun T => S ⊆ T)
  have hsub : (exceptional H).filter (fun T => j ≤ (Q ∩ T).card) ⊆
      (Q.powersetCard j).biUnion F := by
    intro T hT
    obtain ⟨he,ho⟩ := mem_filter.mp hT
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq ho
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hS.trans inter_subset_left,hc⟩,
      mem_filter.mpr ⟨he,hS.trans inter_subset_right⟩⟩
  calc
    _ ≤ ((Q.powersetCard j).biUnion F).card := card_le_card hsub
    _ ≤ ∑ S ∈ Q.powersetCard j, (F S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ Q.powersetCard j, 4 * (Fintype.card I)^(3-j) := by
      apply sum_le_sum
      intro S hS
      have hc := (mem_powersetCard.mp hS).2
      simpa only [F, hc] using exceptional_extensions_card h S (hc.symm ▸ hj)
    _ = _ := by simp

/-- The ordered count of sampled exceptional pairs meeting in j labels. -/
noncomputable def sampledExceptionalOverlap (H : Matrix I I ℚ) (R : Finset I) (j : ℕ) : ℕ := by
  classical
  exact ∑ Q ∈ sampledExceptional H R,
    ((sampledExceptional H R).filter (fun T => (Q ∩ T).card = j)).card

theorem sampled_exceptional_overlap_mean_le (h : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) {j : ℕ} (hj : j ≤ 3) :
    subsetMean r (fun R => (sampledExceptionalOverlap H R j : ℚ)) ≤
      16 * (4 : ℕ).choose j * (order I)^(6-j) * ((r : ℚ) / order I)^(8-j) := by
  classical
  let n := Fintype.card I
  let p : ℚ := r / order I
  let S (Q : Finset I) := (exceptional H).filter (fun T => (Q ∩ T).card = j)
  have he (R : Finset I) : (sampledExceptionalOverlap H R j : ℚ) =
      ∑ Q ∈ exceptional H, ∑ T ∈ S Q, if Q ∪ T ⊆ R then 1 else 0 := by
    simp only [sampledExceptionalOverlap, Nat.cast_sum, sampledExceptional, sum_filter, S]
    apply sum_congr rfl
    intro Q hQ
    by_cases hQR : Q ⊆ R
    · simp only [hQR, ite_true, union_subset_iff, true_and, filter_filter]
      rw [← show (∑ _T ∈ (exceptional H).filter (fun T => T ⊆ R ∧ (Q ∩ T).card = j), (1 : ℚ)) =
           (((exceptional H).filter (fun T => T ⊆ R ∧ (Q ∩ T).card = j)).card : ℚ) from by simp,
        sum_filter]
      apply sum_congr rfl
      intro T _
      split_ifs <;> simp_all
    · simp [hQR, union_subset_iff]
  simp_rw [he]
  rw [subset_mean_sum_comm]
  simp_rw [subset_mean_sum_comm, subset_mean_weighted_inclusion r hr]
  have hb (Q : Finset I) (hQ : Q ∈ exceptional H) :
      (∑ T ∈ S Q, inclusion n r (Q ∪ T).card * 1) ≤
        ((4 : ℕ).choose j : ℚ) * (4 * (order I)^(3-j)) * p^(8-j) := by
    have hQc := ((mem_exceptional H Q).mp hQ).1
    have hc : (S Q).card ≤ (4 : ℕ).choose j * (4 * n^(3-j)) := by
      have hc' := exceptional_meeting_card_le h Q hj
      rw [hQc] at hc'
      exact (card_le_card (fun T hT =>
        mem_filter.mpr ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2.ge⟩)).trans
        hc'
    calc
      _ ≤ ∑ _T ∈ S Q, p^(8-j) := by
        apply sum_le_sum
        intro T hT
        obtain ⟨hTe,hTi⟩ := mem_filter.mp hT
        simp only [mul_one, card_union, hQc, ((mem_exceptional H T).mp hTe).1, hTi]
        exact inclusion_le_pow hr _
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hc
  refine (sum_le_sum hb).trans ?_
  simp only [sum_const, nsmul_eq_mul]
  have hc : ((exceptional H).card : ℚ) ≤ 4 * (order I)^3 := by exact_mod_cast exceptional_card_le h
  calc
    _ ≤ (4 * (order I)^3) * (((4 : ℕ).choose j : ℚ) * (4 * (order I)^(3-j)) * p^(8-j)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [show 6-j = 3+(3-j) by omega, pow_add]
      ring

/-- The total coupling from pairs in sampled exceptional four-sets to pairs outside each four-set. -/
noncomputable def sampledCouplingSq (H : Matrix I I ℚ) (R : Finset I) : ℚ := by
  classical
  exact ∑ Q ∈ sampledExceptional H R, ∑ A ∈ sampledPairs Q,
    ∑ B ∈ (sampledPairs R).filter (fun B => ¬ pairLabels B ⊆ Q), centeredGram H A B ^ 2

theorem sampled_group_row_coupling_le (H : Matrix I I ℚ) (R Q : Finset I)
    (hQ : Q ∈ sampledExceptional H R) (A : PairIndex I) (hA : A ∈ sampledPairs Q) :
    (∑ B ∈ (sampledPairs R).filter (fun B => ¬ pairLabels B ⊆ Q), centeredGram H A B ^ 2) ≤
      sampledCouplingSq H R := by
  classical
  let mass (Q : Finset I) (A : PairIndex I) :=
    ∑ B ∈ (sampledPairs R).filter (fun B => ¬ pairLabels B ⊆ Q), centeredGram H A B ^ 2
  have hnonneg (Q : Finset I) (A : PairIndex I) : 0 ≤ mass Q A :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have hrow : mass Q A ≤ ∑ A' ∈ sampledPairs Q, mass Q A' :=
    single_le_sum (fun A' _ => hnonneg Q A') hA
  exact hrow.trans (single_le_sum (f := fun Q => ∑ A' ∈ sampledPairs Q, mass Q A')
    (fun Q _ => sum_nonneg (fun A' _ => hnonneg Q A')) hQ)

private theorem union_with_pair_card {Q : Finset I} {B : PairIndex I} (hQ : Q.card = 4)
    (hB : ¬ pairLabels B ⊆ Q) :
    (Q ∪ pairLabels B).card = if Disjoint Q (pairLabels B) then 6 else 5 := by
  by_cases hd : Disjoint Q (pairLabels B)
  · simp [card_union_of_disjoint hd, hQ, hd]
  · have hpos : 0 < (Q ∩ pairLabels B).card := by
      rw [card_pos, ← not_disjoint_iff_nonempty_inter]
      exact hd
    have hle : (Q ∩ pairLabels B).card ≤ 2 := by
      simpa using card_le_card (inter_subset_right : Q ∩ pairLabels B ⊆ pairLabels B)
    have hne : (Q ∩ pairLabels B).card ≠ 2 := by
      intro he
      have hh := eq_of_subset_of_card_le (inter_subset_right : Q ∩ pairLabels B ⊆ pairLabels B)
        (by simp [he])
      exact hB (hh ▸ (inter_subset_left : Q ∩ pairLabels B ⊆ Q))
    simp only [hd, ite_false, card_union, hQ, pair_labels_card]
    omega

private theorem centered_meeting_four_mass_le (h : ButsonTowers.IsHadamard H)
    (Q : Finset I) (hQ : Q.card = 4) (A : PairIndex I) :
    (∑ B ∈ univ.filter (fun B : PairIndex I => ¬ Disjoint Q (pairLabels B)),
      centeredGram H A B ^ 2) ≤ 4 := by
  rw [sum_filter]
  calc
    _ ≤ ∑ B : PairIndex I, ∑ v ∈ Q,
        if v ∈ pairLabels B then centeredGram H A B ^ 2 else 0 := by
      apply sum_le_sum
      intro B _
      by_cases hd : Disjoint Q (pairLabels B)
      · simp only [hd, not_true_eq_false, ite_false]
        exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      · obtain ⟨v,hv⟩ := not_disjoint_iff_nonempty_inter.mp hd
        rw [ite_eq_left hd]
        have hterm := single_le_sum (f := fun v =>
          if v ∈ pairLabels B then centeredGram H A B ^ 2 else 0)
          (fun a (_ : a ∈ Q) => by split_ifs <;> positivity) (mem_inter.mp hv).1
        simpa [(mem_inter.mp hv).2] using hterm
    _ = ∑ v ∈ Q, ∑ B ∈ univ.filter (fun B : PairIndex I => v ∈ pairLabels B),
        centeredGram H A B ^ 2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [sum_filter]
    _ ≤ ∑ _v ∈ Q, (1 : ℚ) := sum_le_sum (fun v _ => centered_star_mass_le h A v)
    _ = _ := by simp [hQ]

set_option maxHeartbeats 800000 in
theorem sampled_coupling_mean_le (h : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) :
    let p : ℚ := r / order I
    subsetMean r (sampledCouplingSq H) ≤ 24 * (order I)^3 * p^4 * (order I * p^2 + 4 * p) := by
  classical
  dsimp only
  let n := Fintype.card I
  let p : ℚ := r / order I
  let W := centeredGram H
  let outer (Q : Finset I) := (univ : Finset (PairIndex I)).filter (fun B => ¬ pairLabels B ⊆ Q)
  have hp : 0 ≤ p := by positivity
  have he (R : Finset I) : sampledCouplingSq H R =
      ∑ Q ∈ exceptional H, ∑ A ∈ sampledPairs Q, ∑ B ∈ outer Q,
        if Q ∪ pairLabels B ⊆ R then W A B ^ 2 else 0 := by
    simp only [sampledCouplingSq, sampledExceptional, sum_filter, outer]
    apply sum_congr rfl
    intro Q _
    by_cases hQR : Q ⊆ R
    · simp only [sampledPairs, sum_filter, hQR, ite_true, union_subset_iff, true_and]
      apply sum_congr rfl
      intro A _
      by_cases hA : pairLabels A ⊆ Q
      · simp only [hA, ite_true]
        apply sum_congr rfl
        intro B _
        split_ifs <;> simp_all [W]
      · simp [hA]
    · simp [hQR, union_subset_iff]
  rw [show sampledCouplingSq H = fun R => _ from funext he]
  simp_rw [subset_mean_sum_comm, subset_mean_weighted_inclusion r hr]
  let q := inclusion n r 4
  have hq : 0 ≤ q := inclusion_nonneg _ _ _
  have hpart (Q : Finset I) (hQ : Q ∈ exceptional H) (A : PairIndex I) :
      (∑ B ∈ outer Q, inclusion n r (Q ∪ pairLabels B).card * W A B ^ 2) ≤
        q * (order I * p^2 + 4 * p) := by
    have hQc := ((mem_exceptional H Q).mp hQ).1
    calc
      _ ≤ ∑ B ∈ outer Q,
          q * (p^2 * W A B ^ 2 + if Disjoint Q (pairLabels B) then 0 else p * W A B ^ 2) := by
        apply sum_le_sum
        intro B hB
        have hc := union_with_pair_card hQc (mem_filter.mp hB).2
        have hcard : (Q ∪ pairLabels B).card ≤ n := card_le_univ _
        split_ifs at hc ⊢ with hd
        · rw [hc] at hcard ⊢
          have him := inclusion_extend_le (k := 4) (v := 2) hr hcard
          simpa [q, mul_assoc] using mul_le_mul_of_nonneg_right him (sq_nonneg (W A B))
        · rw [hc] at hcard ⊢
          have him := inclusion_extend_le (k := 4) (v := 1) hr hcard
          have hh := mul_le_mul_of_nonneg_right him (sq_nonneg (W A B))
          simp only [pow_one] at hh
          rw [mul_add]
          have hh' : inclusion n r 5 * W A B ^ 2 ≤ q * (p * W A B ^ 2) := by
            simpa [q, p, n, mul_assoc] using hh
          exact hh'.trans (le_add_of_nonneg_left (show 0 ≤ q * (p^2 * W A B ^ 2) by positivity))
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ hq
        have hrow : ∑ B ∈ outer Q, W A B ^ 2 ≤ order I := by
          have he := sum_le_sum_of_subset_of_nonneg (subset_univ (outer Q))
            (fun B _ _ => sq_nonneg (W A B))
          change _ ≤ ∑ B, centeredGram H A B ^ 2 at he
          rw [centered_row_mass h A] at he
          have hn : 0 ≤ order I := by positivity
          linarith
        have hm : (∑ B ∈ outer Q, if Disjoint Q (pairLabels B) then 0 else p * W A B ^ 2) ≤ 4 * p := by
          have he' (B : PairIndex I) :
              (if Disjoint Q (pairLabels B) then 0 else p * W A B ^ 2) =
              if ¬ Disjoint Q (pairLabels B) then p * W A B ^ 2 else 0 := by
            by_cases hd : Disjoint Q (pairLabels B) <;> simp [hd]
          simp_rw [he']
          rw [← sum_filter]
          have hsub : (outer Q).filter (fun B => ¬ Disjoint Q (pairLabels B)) ⊆
              univ.filter (fun B => ¬ Disjoint Q (pairLabels B)) := by intro B hB; simp_all
          have hl := sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => mul_nonneg hp (sq_nonneg (W A B)))
          simp only [← mul_sum] at hl
          rw [← mul_sum, mul_comm (4 : ℚ)]
          exact hl.trans (mul_le_mul_of_nonneg_left (centered_meeting_four_mass_le h Q hQc A) hp)
        rw [mul_comm (order I) (p^2)]
        exact add_le_add (mul_le_mul_of_nonneg_left hrow (pow_nonneg hp _)) hm
  calc
    _ ≤ ∑ Q ∈ exceptional H, ∑ _A ∈ sampledPairs Q, q * (order I * p^2 + 4 * p) :=
      sum_le_sum (fun Q hQ => sum_le_sum (fun A _ => hpart Q hQ A))
    _ = ((exceptional H).card : ℚ) * (6 * (q * (order I * p^2 + 4 * p))) := by
      have he' (Q : Finset I) (hQ : Q ∈ exceptional H) :
          ∑ _A ∈ sampledPairs Q, q * (order I * p^2 + 4 * p) =
          6 * (q * (order I * p^2 + 4 * p)) := by
        simp only [sum_const, nsmul_eq_mul, sampled_pairs_card,
          ((mem_exceptional H Q).mp hQ).1]
        norm_num [Nat.choose]
      rw [sum_congr rfl he']
      simp
    _ ≤ _ := by
      have hc : ((exceptional H).card : ℚ) ≤ 4 * (order I)^3 := by exact_mod_cast exceptional_card_le h
      have hb : q ≤ p^4 := inclusion_le_pow hr _
      calc
        _ ≤ (4 * (order I)^3) * (6 * (p^4 * (order I * p^2 + 4 * p))) := by
          apply mul_le_mul hc
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity)) (by norm_num)
          · positivity
          · positivity
        _ = _ := by ring

end WholeLines
