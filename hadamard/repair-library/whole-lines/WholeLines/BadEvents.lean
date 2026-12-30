import WholeLines.Conditions
import WholeLines.GramProbability

/-! Finite bounds for overlap and minority column loss in the critical sample. -/

open Finset Matrix

noncomputable section
namespace WholeLines
open Classical

variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}

omit [LinearOrder I] in
private theorem subset_mean_mono (r : ℕ) {f g : Finset I → ℚ} (h : ∀ R, f R ≤ g R) :
    subsetMean r f ≤ subsetMean r g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun R _ => h R)) (Nat.cast_nonneg _)

theorem uniform_not_separated_le_by_size (hh : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) :
    Draw.uniform r (fun R : Finset I => ¬Separated H R) ≤
      ∑ j ∈ Icc 1 3, 16 * ((4 : ℕ).choose j : ℝ) * (Fintype.card I : ℝ)^(6-j) *
        ((r : ℝ) / Fintype.card I)^(8-j) := by
  rw [Draw.uniform_eq_mean]
  change (subsetMean r (fun R => @ite ℚ
      (¬(sampledExceptional H R : Set (Finset I)).Pairwise Disjoint)
      (Classical.propDecidable _) 1 0) : ℝ) ≤ _
  simpa only [order, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat] using
    Rat.cast_mono (K := ℝ) (sampled_exceptional_intersection_failure_le hh r hr)

theorem uniform_not_separated_le (hh : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) :
    Draw.uniform r (fun R : Finset I => ¬Separated H R) ≤
      96 * ((Fintype.card I : ℝ)^5 * ((r : ℝ) / Fintype.card I)^7 +
        (Fintype.card I : ℝ)^4 * ((r : ℝ) / Fintype.card I)^6 +
        (Fintype.card I : ℝ)^3 * ((r : ℝ) / Fintype.card I)^5) := by
  calc
    _ ≤ ∑ j ∈ Icc 1 3, 16 * ((4 : ℕ).choose j : ℝ) * (Fintype.card I : ℝ)^(6-j) *
        ((r : ℝ) / Fintype.card I)^(8-j) := uniform_not_separated_le_by_size hh r hr
    _ ≤ ∑ j ∈ Icc 1 3, 96 * (Fintype.card I : ℝ)^(6-j) *
        ((r : ℝ) / Fintype.card I)^(8-j) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hjlo,hjhi⟩ := mem_Icc.mp hj
      have hjchoose : (4 : ℕ).choose j ≤ 6 := by interval_cases j <;> decide
      have hchoose : ((4 : ℕ).choose j : ℝ) ≤ 6 := by exact_mod_cast hjchoose
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    _ = _ := by
      rw [show Icc (1 : ℕ) 3 = {1,2,3} by decide]
      simp
      ring

private theorem parity_is_sign (hh : ButsonTowers.IsHadamard H) (Q : Finset I) (j : I) :
    (∏ i ∈ Q, H i j) = 1 ∨ (∏ i ∈ Q, H i j) = -1 := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert i Q hi ih =>
    rw [prod_insert hi]
    rcases hh.2.1 i j with h|h <;> rcases ih with e|e <;> simp [h,e]

theorem exists_minority_column (hh : ButsonTowers.IsHadamard H) {Q : Finset I}
    (he : Q ∈ exceptional H) (hnc : Q ∉ closedSets H) :
    ∃ j : I, (∏ i ∈ Q, H i j) * quartic H Q < 0 := by
  obtain ⟨hcard,hval⟩ := (mem_exceptional H Q).mp he
  have hne : quartic H Q ≠ 0 := abs_pos.mp (by linarith)
  by_contra! hn
  apply hnc
  refine mem_closedSets.mpr ⟨hcard, ?_⟩
  intro j k
  have hj' := hn j
  have hk' := hn k
  rcases parity_is_sign hh Q j with hj|hj <;> rcases parity_is_sign hh Q k with hk|hk
  · rw [hj,hk]
  · rw [hj,one_mul] at hj'
    rw [hk,neg_one_mul] at hk'
    exact (hne (by linarith)).elim
  · rw [hj,neg_one_mul] at hj'
    rw [hk,one_mul] at hk'
    exact (hne (by linarith)).elim
  · rw [hj,hk]

omit [LinearOrder I] in
private theorem both_eq_iterated_mean (r c : ℕ) (P : Finset I → Finset I → Prop) :
    both r c P =
      (subsetMean r (fun R => subsetMean c (fun C => if P R C then 1 else 0)) : ℝ) := by
  simp only [subsetMean, both, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast,
    apply_ite, Rat.cast_one, Rat.cast_zero, Draw.ind]
  rw [← sum_div, div_div, mul_comm ((Fintype.card I).choose c : ℝ)]

theorem both_not_witnesses_le_mean (hh : ButsonTowers.IsHadamard H)
    (r c : ℕ) (hc : c ≤ Fintype.card I) :
    both r c (fun R C => ¬Witnesses H R C) ≤
      (subsetMean r (fun R => ((sampledExceptional H R).card : ℚ)) : ℝ) *
        ((c : ℝ) / Fintype.card I) := by
  have hI : Nonempty I := Fintype.card_pos_iff.mp hh.1
  let column (Q : Finset I) : I :=
    if h : Q ∈ exceptional H ∧ Q ∉ closedSets H
      then (exists_minority_column hh h.1 h.2).choose
      else Classical.choice hI
  have column_spec (Q : Finset I) (he : Q ∈ exceptional H) (hnc : Q ∉ closedSets H) :
      (∏ i ∈ Q, H i (column Q)) * quartic H Q < 0 := by
    have h : Q ∈ exceptional H ∧ Q ∉ closedSets H := ⟨he,hnc⟩
    simpa only [column, dite_eq_left h] using (exists_minority_column hh he hnc).choose_spec
  have indicator_le (R C : Finset I) :
      @ite ℚ (¬Witnesses H R C) (Classical.propDecidable _) 1 0 ≤
        ∑ Q ∈ sampledExceptional H R, if column Q ∈ C then 1 else 0 := by
    by_cases h : Witnesses H R C
    · rw [ite_eq_right (not_not_intro h)]
      exact sum_nonneg fun T _ => by split_ifs <;> norm_num
    · rw [ite_eq_left h]
      simp only [Witnesses, not_forall] at h
      obtain ⟨Q,hQ,hnc,hlost⟩ := h
      have hcQ : column Q ∈ C := by
        by_contra hn
        exact hlost ⟨column Q, hn, column_spec Q ((mem_sampled_exceptional H R Q).mp hQ).1 hnc⟩
      calc
        _ = (if column Q ∈ C then (1 : ℚ) else 0) := by simp [hcQ]
        _ ≤ _ := single_le_sum (f := fun T => if column T ∈ C then (1 : ℚ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hQ
  have inner (R : Finset I) :
      subsetMean c (fun C => @ite ℚ (¬Witnesses H R C) (Classical.propDecidable _) 1 0) ≤
        ((sampledExceptional H R).card : ℚ) * ((c : ℚ) / Fintype.card I) := by
    calc
      _ ≤ subsetMean c (fun C => ∑ Q ∈ sampledExceptional H R,
            if column Q ∈ C then 1 else 0) := subset_mean_mono c (indicator_le R)
      _ = _ := by
        rw [subset_mean_sum_comm]
        simp_rw [← singleton_subset_iff, subset_mean_inclusion c hc, card_singleton]
        simp [inclusion]
  have h := subset_mean_mono r inner
  have factor :
      subsetMean r (fun R => ((sampledExceptional H R).card : ℚ) * ((c : ℚ) / Fintype.card I)) =
        subsetMean r (fun R => ((sampledExceptional H R).card : ℚ)) *
          ((c : ℚ) / Fintype.card I) := by
    unfold subsetMean
    rw [← sum_mul, mul_div_right_comm]
  rw [factor] at h
  rw [both_eq_iterated_mean]
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using Rat.cast_mono (K := ℝ) h

theorem both_not_witnesses_le (hh : ButsonTowers.IsHadamard H)
    (r c : ℕ) (hr : r ≤ Fintype.card I) (hc : c ≤ Fintype.card I) :
    both r c (fun R C => ¬Witnesses H R C) ≤
      4 * (Fintype.card I : ℝ)^3 * ((r : ℝ) / Fintype.card I)^4 *
        ((c : ℝ) / Fintype.card I) := by
  refine (both_not_witnesses_le_mean hh r c hc).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [order, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat] using Rat.cast_mono (K := ℝ) (sampled_exceptional_count_mean_le hh r hr)

end WholeLines
