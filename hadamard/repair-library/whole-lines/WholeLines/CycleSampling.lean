import WholeLines.StarCycles

/-! The signed cycle estimates after fixed-size sampling. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {H : Matrix I I ℚ}

theorem cycle_class_shared_disjoint_le (h : ButsonTowers.IsHadamard H) :
    |cycleClass H 1 0| ≤ 2 * (order I)^3 := by
  have h₁ := abs_le.mp (cycle_class_shared_shared_le h)
  have h₂ := cycle_class_shared_repeat h
  have he := cycle_shared_band_zero h
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (order I), show 0 ≤ (order I)^3 by positivity]

private theorem cycle_repeat_left (h : ButsonTowers.IsHadamard H) :
    (∑ j : CycleIndex I, if j.1.1 = j.1.2 then cycleWeight H j else 0) =
      (Fintype.card (PairIndex I) : ℚ) * (order I / 2 - 1)^2 := by
  let W := centeredGram H
  simp only [Fintype.sum_prod_type]
  have hsum (A B : PairIndex I) :
      (∑ X : PairIndex I, ∑ Y : PairIndex I,
        if A = B then cycleWeight H ((A,B),(X,Y)) else 0) =
      if A = B then ((W * W) A B)^2 else 0 := by
    by_cases he : A = B
    · simp only [he, ite_true]
      exact cycle_sum_middle H B B
    · simp only [he, ite_false, sum_const_zero]
  simp_rw [hsum, sum_ite_eq, mem_univ, ite_true]
  have hd (A : PairIndex I) : (W * W) A A = order I / 2 - 1 := by
    simpa [W, Matrix.mul_apply, ← centered_gram_symm H A, pow_two] using centered_row_mass h A
  simp [hd]

private theorem cycle_repeat_right (h : ButsonTowers.IsHadamard H) :
    (∑ j : CycleIndex I, if j.2.1 = j.2.2 then cycleWeight H j else 0) =
      (Fintype.card (PairIndex I) : ℚ) * (order I / 2 - 1)^2 := by
  rw [← (Equiv.prodComm (PairIndex I × PairIndex I) (PairIndex I × PairIndex I)).sum_comp,
    ← cycle_repeat_left h]
  apply sum_congr rfl
  intro j _
  change (if j.1.1 = j.1.2 then cycleWeight H j.swap else 0) = _
  rw [cycle_weight_swap]

theorem cycle_repeat_mass_le (h : ButsonTowers.IsHadamard H) :
    let rep := ∑ j : CycleIndex I, if j.1.1 = j.1.2 ∨ j.2.1 = j.2.2 then cycleWeight H j else 0
    0 ≤ rep ∧ rep ≤ 2 * (order I)^4 := by
  dsimp only
  have hpos (j : CycleIndex I) (hj : j.1.1 = j.1.2 ∨ j.2.1 = j.2.2) :
      0 ≤ cycleWeight H j := by
    rcases j with ⟨⟨A,B⟩,⟨X,Y⟩⟩
    rcases hj with he | he
    · change A = B at he
      subst B
      simp only [cycleWeight, cycle]
      nlinarith only [sq_nonneg (centeredGram H A X * centeredGram H A Y)]
    · change X = Y at he
      subst Y
      simp only [cycleWeight, cycle]
      nlinarith only [sq_nonneg (centeredGram H A X * centeredGram H B X)]
  constructor
  · exact sum_nonneg (fun j _ => by split_ifs with h_eq; exact hpos _ h_eq; rfl)
  calc
    _ ≤ ∑ j : CycleIndex I, ((if j.1.1 = j.1.2 then cycleWeight H j else 0) +
          (if j.2.1 = j.2.2 then cycleWeight H j else 0)) := by
      apply sum_le_sum
      intro j _
      by_cases ha : j.1.1 = j.1.2 <;> by_cases hx : j.2.1 = j.2.2
      · simp [ha, hx, hpos j (Or.inl ha)]
      · simp [ha, hx]
      · simp [ha, hx]
      · simp [ha, hx]
    _ = 2 * ((Fintype.card (PairIndex I) : ℚ) * (order I / 2 - 1)^2) := by
      rw [sum_add_distrib, cycle_repeat_left h, cycle_repeat_right h, two_mul]
    _ ≤ _ := by
      have hn : 1 ≤ order I := by exact_mod_cast (show 1 ≤ Fintype.card I from h.1)
      have hβ : (order I / 2 - 1)^2 ≤ (order I)^2 := by nlinarith
      have hc : (Fintype.card (PairIndex I) : ℚ) ≤ (order I)^2 := by
        linarith [pair_index_card_bound (I := I), sq_nonneg (order I)]
      have hl := mul_le_mul hc hβ (sq_nonneg (order I / 2 - 1)) (sq_nonneg (order I))
      nlinarith

theorem cycle_class_disjoint_disjoint_le (h : ButsonTowers.IsHadamard H) :
    |cycleClass H 0 0| ≤ 12 * (order I)^5 := by
  have he : (∑ j : CycleIndex I, cycleWeight H j) =
      cycleClass H 0 0 + cycleClass H 0 1 + cycleClass H 1 0 + cycleClass H 1 1 +
      ∑ j : CycleIndex I, if j.1.1 = j.1.2 ∨ j.2.1 = j.2.2 then cycleWeight H j else 0 := by
    simp only [cycleClass, ← sum_add_distrib, ← overlap_eq_two_iff]
    apply sum_congr rfl
    intro j _
    have ha := overlap_le_two j.1.1 j.1.2
    have hx := overlap_le_two j.2.1 j.2.2
    rcases (show overlap j.1.1 j.1.2 = 0 ∨ overlap j.1.1 j.1.2 = 1 ∨
        overlap j.1.1 j.1.2 = 2 by omega) with ha | ha | ha <;>
      rcases (show overlap j.2.1 j.2.2 = 0 ∨ overlap j.2.1 j.2.2 = 1 ∨
        overlap j.2.1 j.2.2 = 2 by omega) with hx | hx | hx <;> simp [ha,hx]
  have h₀ := full_cycle_sum_le h
  have h₁ := abs_le.mp (cycle_class_shared_disjoint_le h)
  have h₂ := abs_le.mp (cycle_class_shared_shared_le h)
  have h₃ := cycle_repeat_mass_le h
  rw [cycle_class_swap H 0 1] at he
  have hn : 1 ≤ order I := by exact_mod_cast (show 1 ≤ Fintype.card I from h.1)
  have hc : (order I)^3 ≤ (order I)^4 := by
    nlinarith [mul_nonneg (show 0 ≤ (order I)^3 by positivity) (sub_nonneg.mpr hn)]
  have hd : (order I)^4 ≤ (order I)^5 := by
    nlinarith [mul_nonneg (show 0 ≤ (order I)^4 by positivity) (sub_nonneg.mpr hn)]
  exact abs_le.mpr ⟨by linarith [h₀.1,h₁.2,h₂.2,h₃.2], by linarith [h₀.2,h₁.1,h₂.1,h₃.1]⟩

def sampledCycleClass (H : Matrix I I ℚ) (R : Finset I) (u v : ℕ) : ℚ :=
  ∑ j : CycleIndex I, if cycleLabels j ⊆ R ∧
    (overlap j.1.1 j.1.2 = u ∧ overlap j.2.1 j.2.2 = v) then cycleWeight H j else 0

theorem sampled_cycle_class_mean (h : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) (u v : ℕ) :
    subsetMean r (fun R => sampledCycleClass H R u v) =
      inclusion (Fintype.card I) r (8 - u - v) * cycleClass H u v := by
  classical
  let S := (univ : Finset (CycleIndex I)).filter (fun j =>
    (overlap j.1.1 j.1.2 = u ∧ overlap j.2.1 j.2.2 = v) ∧ cycleWeight H j ≠ 0)
  have he (R : Finset I) :
      sampledCycleClass H R u v = ∑ j ∈ S, if cycleLabels j ⊆ R then cycleWeight H j else 0 := by
    simp only [S, sampledCycleClass, sum_filter]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  simp_rw [he]
  rw [subset_mean_sum_fixed_size S r (8-u-v) hr cycleLabels (cycleWeight H)]
  · congr 1
    simp only [S, cycleClass, sum_filter]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  · intro j hj
    obtain ⟨⟨h₁,h₂⟩,hw⟩ := (mem_filter.mp hj).2
    rw [cycle_labels_card h j hw, h₁, h₂]

private theorem sampled_offdiag_cycles (H : Matrix I I ℚ) (R : Finset I) :
    sampledOffdiagSq H R =
      ∑ j : CycleIndex I, if cycleLabels j ⊆ R ∧ j.1.1 ≠ j.1.2 then cycleWeight H j else 0 := by
  let W := centeredGram H
  let S := sampledPairs R
  have hinner (A B : PairIndex I) :
      (∑ X ∈ S, W A X * W X B)^2 =
      ∑ X ∈ S, ∑ Y ∈ S, cycleWeight H ((A,B),(X,Y)) := by
    rw [pow_two, sum_mul_sum]
    simp only [cycleWeight, cycle, ← centered_gram_symm H B, W, mul_assoc]
  have hsample (A B : PairIndex I) :
      (∑ X : PairIndex I, ∑ Y : PairIndex I,
        if pairLabels X ⊆ R ∧ pairLabels Y ⊆ R then cycleWeight H ((A,B),(X,Y)) else 0) =
      ∑ X ∈ S, ∑ Y ∈ S, cycleWeight H ((A,B),(X,Y)) := by
    rw [← sum_ite_mem_eq S]
    apply sum_congr rfl
    intro X _
    by_cases hx : X ∈ S
    · have hxp := (mem_sampled_pairs R X).mp hx
      simp only [hx, hxp, ite_true, true_and]
      simp only [← mem_sampled_pairs R, ← sum_ite_mem_eq S]
      rfl
    · have hxp : ¬ pairLabels X ⊆ R := fun he => hx ((mem_sampled_pairs R X).mpr he)
      simp only [hx, hxp, ite_false, false_and, sum_const_zero]
  unfold sampledOffdiagSq
  change (∑ A ∈ S, ∑ B ∈ S, if A = B then 0 else (∑ X ∈ S, W A X * W X B)^2) = _
  simp only [Fintype.sum_prod_type, cycleLabels, union_subset_iff]
  rw [← sum_ite_mem_eq S]
  apply sum_congr rfl
  intro A _
  by_cases ha : A ∈ S
  · have hap := (mem_sampled_pairs R A).mp ha
    simp only [ha, hap, true_and, ite_true]
    rw [← sum_ite_mem_eq S]
    apply sum_congr rfl
    intro B _
    by_cases hb : B ∈ S
    · have hbp := (mem_sampled_pairs R B).mp hb
      by_cases he : A = B
      · simp [he]
      · have hh (X Y : PairIndex I) :
            (((pairLabels X ⊆ R ∧ pairLabels Y ⊆ R) ∧ A ≠ B)) ↔
              pairLabels X ⊆ R ∧ pairLabels Y ⊆ R := and_iff_left he
        simp only [hb, hbp, true_and, ite_true, he, ite_false, hh]
        rw [hinner A B, hsample]
    · have hbp : ¬ pairLabels B ⊆ R := fun he => hb ((mem_sampled_pairs R B).mpr he)
      simp only [hb, hbp, ite_false, false_and, sum_const_zero]
  · have hap : ¬ pairLabels A ⊆ R := fun he => ha ((mem_sampled_pairs R A).mpr he)
    simp only [ha, hap, ite_false, false_and, sum_const_zero]

private theorem sampled_double_cycles (H : Matrix I I ℚ) (R : Finset I) :
    sampledDoubleMass H R =
      ∑ j : CycleIndex I,
        if cycleLabels j ⊆ R ∧ j.1.1 ≠ j.1.2 ∧ j.2.1 = j.2.2 then cycleWeight H j else 0 := by
  let S := sampledPairs R
  let W := centeredGram H
  have hsum : (∑ j : CycleIndex I,
      if cycleLabels j ⊆ R ∧ j.1.1 ≠ j.1.2 ∧ j.2.1 = j.2.2 then cycleWeight H j else 0) =
      ∑ A ∈ S, ∑ B ∈ S, ∑ X ∈ S,
        if A = B then 0 else W X A ^ 2 * W X B ^ 2 := by
    simp only [Fintype.sum_prod_type, cycleLabels, S, sampledPairs, sum_filter, union_subset_iff]
    apply sum_congr rfl
    intro A _
    by_cases ha : pairLabels A ⊆ R
    · simp only [ha, true_and, ite_true]
      apply sum_congr rfl
      intro B _
      by_cases hb : pairLabels B ⊆ R
      · simp only [hb, true_and, ite_true]
        apply sum_congr rfl
        intro X _
        by_cases hx : pairLabels X ⊆ R
        · simp only [hx, true_and, ite_true]
          by_cases he : A = B
          · simp [he]
          · simp only [he, ite_false]
            have hcollapse : (∑ Y : PairIndex I, if pairLabels Y ⊆ R ∧ A ≠ B ∧ X = Y
                then cycleWeight H ((A,B),(X,Y)) else 0) = cycleWeight H ((A,B),(X,X)) := by
              rw [sum_eq_single X]
              · simp [hx, he]
              · intro Y _ hy
                simp [hy.symm]
              · simp
            rw [hcollapse]
            simp only [cycleWeight, cycle, W]
            rw [centered_gram_symm H A X, centered_gram_symm H B X]
            ring
        · simp [hx]
      · simp [hb]
    · simp [ha]
  rw [hsum]
  unfold sampledDoubleMass
  change (∑ X ∈ S, ∑ A ∈ S, ∑ B ∈ S, _) = _
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem sampled_offdiag_cycle_decomp (H : Matrix I I ℚ) (R : Finset I) :
    sampledOffdiagSq H R = sampledDoubleMass H R + sampledCycleClass H R 0 0 +
      sampledCycleClass H R 0 1 + sampledCycleClass H R 1 0 + sampledCycleClass H R 1 1 := by
  classical
  simp only [sampled_offdiag_cycles, sampled_double_cycles, sampledCycleClass, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hr : cycleLabels j ⊆ R
  · simp only [hr, true_and]
    have eqA := overlap_eq_two_iff j.1.1 j.1.2
    have eqX := overlap_eq_two_iff j.2.1 j.2.2
    simp only [not_congr eqA.symm, ← eqX]
    have ha := overlap_le_two j.1.1 j.1.2
    have hx := overlap_le_two j.2.1 j.2.2
    rcases (show overlap j.1.1 j.1.2 = 0 ∨ overlap j.1.1 j.1.2 = 1 ∨
        overlap j.1.1 j.1.2 = 2 by omega) with ha | ha | ha <;>
      rcases (show overlap j.2.1 j.2.2 = 0 ∨ overlap j.2.1 j.2.2 = 1 ∨
        overlap j.2.1 j.2.2 = 2 by omega) with hx | hx | hx <;> simp [ha,hx]
  · simp [hr]

theorem sampled_offdiag_mean_le (h : ButsonTowers.IsHadamard H) (r : ℕ)
    (hr : r ≤ Fintype.card I) :
    let p : ℚ := r / order I
    subsetMean r (sampledOffdiagSq H) ≤
      (order I)^3 * p^5 + (order I)^4 * p^6 + (order I)^3 * p^6 +
        4 * (order I)^3 * p^7 + 12 * (order I)^5 * p^8 := by
  dsimp only
  let p : ℚ := r / order I
  have hadd (f g : Finset I → ℚ) :
      subsetMean r (fun R => f R + g R) = subsetMean r f + subsetMean r g := by
    unfold subsetMean
    rw [sum_add_distrib, add_div]
  have he : subsetMean r (sampledOffdiagSq H) =
      subsetMean r (sampledDoubleMass H) + subsetMean r (fun R => sampledCycleClass H R 0 0) +
      subsetMean r (fun R => sampledCycleClass H R 0 1) +
      subsetMean r (fun R => sampledCycleClass H R 1 0) +
      subsetMean r (fun R => sampledCycleClass H R 1 1) := by
    simp_rw [show sampledOffdiagSq H = fun R => _ from funext (sampled_offdiag_cycle_decomp H), hadd]
  rw [he]
  simp only [sampled_cycle_class_mean h r hr]
  have hb := sampled_double_mass_mean_le h r hr
  have hs (u v : ℕ) {C : ℚ} (hC : 0 ≤ C) (hcl : |cycleClass H u v| ≤ C) :
      inclusion (Fintype.card I) r (8 - u - v) * cycleClass H u v ≤
        C * p^(8 - u - v) := by
    rw [mul_comm C]
    calc
      _ ≤ inclusion (Fintype.card I) r (8-u-v) * C :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcl) (inclusion_nonneg _ _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (inclusion_le_pow hr _) hC
  have h00 := hs 0 0 (by positivity) (cycle_class_disjoint_disjoint_le h)
  have h10 := hs 1 0 (by positivity) (cycle_class_shared_disjoint_le h)
  have h01 := hs 0 1 (by positivity) (cycle_class_swap H 0 1 ▸ cycle_class_shared_disjoint_le h)
  have h11 := hs 1 1 (by positivity) (cycle_class_shared_shared_le h)
  change _ ≤ (order I)^3 * p^5 + (order I)^4 * p^6 + (order I)^3 * p^6 +
    4 * (order I)^3 * p^7 + 12 * (order I)^5 * p^8
  dsimp only at hb
  norm_num at h00 h10 h01 h11
  change subsetMean r (sampledDoubleMass H) ≤ (order I)^3 * p^5 + (order I)^4 * p^6 at hb
  linarith

end WholeLines
