import ListRepair.RowRecord

open Matrix
open scoped BigOperators

namespace ListRepair

noncomputable section

open Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem inferredRowLoad_nonneg (C : ℚ) (X : Matrix I I ℚ) {q s : ℕ}
    (record : Fin s → RowDraw I q) (i : I) : 0 ≤ inferredRowLoad C X record i :=
  (gramLoad_nonneg C X i).trans (le_max_left ..)

/-- Each draw can pay for the charged rows using its column's score energy. -/
theorem draw_charge_bound {X H : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
    {C : ℚ} (hC : 1 ≤ C) (ht : (editCount X H : ℚ) ≤ C * order I)
    (k : I) (hk : 0 < rowLoad (difference X H) k) :
    ∑ i, (if scoreThreshold C / 4 ≤ |normalizedScore X (difference X H) i k|
      then rowLoad (difference X H) k else 0) ≤
      16 * scoreConstant C * order I / scoreThreshold C ^ 2 := by
  let D := difference X H
  let a := scoreThreshold C
  let r := rowLoad D k
  have ha : 0 < a := by unfold a scoreThreshold witnessScale; positivity
  have hp : 0 < (a / 4) ^ 2 := by positivity
  have hk' : 0 < r := hk
  have henergy := scoreEnergy_rows hH (split_difference hX hH.2.1) k
  have hr : ∑ j, D k j ^ 2 = r := by
    unfold r rowLoad
    apply Finset.sum_congr rfl
    intro j _
    rw [← sq_abs (D k j)]
    change |difference X H k j| ^ 2 = |difference X H k j|
    rw [difference_abs hX]
    by_cases hj : X k j ≠ H k j <;> simp [indicator, hj]
  rw [energyDifference hX, ← editCount_eq_size, hr] at henergy
  have henergy' : ∑ i, (X * Dᵀ) i k ^ 2 ≤ scoreConstant C * order I * r :=
    henergy.trans (mul_le_mul_of_nonneg_right (by unfold scoreConstant; linarith) hk'.le)
  have hpoint (i : I) :
      (a / 4) ^ 2 * r * (if a / 4 ≤ |normalizedScore X D i k| then r else 0) ≤
        (X * Dᵀ) i k ^ 2 := by
    split
    · rename_i hi
      rw [normalizedScore, abs_div, abs_of_pos hk'] at hi
      have hh := (le_div_iff₀ hk').mp hi
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ a / 4 * r) hh 2
      rw [sq_abs, mul_pow, pow_two r] at hsq
      simpa only [mul_assoc] using hsq
    · simp [sq_nonneg]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  rw [← Finset.mul_sum] at hsum
  have htot := hsum.trans henergy'
  apply (le_div_iff₀ (by positivity : 0 < scoreThreshold C ^ 2)).mpr
  apply (mul_le_mul_iff_right₀ hk').mp
  change r * ((∑ i, if a / 4 ≤ |normalizedScore X D i k| then r else 0) * a ^ 2) ≤ _
  nlinarith only [htot]

private def genuinePass (C : ℚ) (X D : Matrix I I ℚ)
    {q s : ℕ} (record : Fin s → RowDraw I q) (i : I) (k : Fin s) : Prop :=
  passes C X (record k) i ∧
    (quantileLoad C X record i : ℚ) ≤ (record k).2.1.val ∧
    scoreThreshold C / 4 ≤ |normalizedScore X D i (record k).1|

set_option maxHeartbeats 900000 in
private theorem quantile_charge {X D : Matrix I I ℚ} {C : ℚ}
    {q s : ℕ} (record : Fin s → RowDraw I q) (i : I)
    (hfalse : (∑ k, indicator (passes C X (record k) i ∧
        |normalizedScore X D i (record k).1| < scoreThreshold C / 4)) ≤
          (s : ℚ) * witnessProbability C / 4) :
    ((s : ℚ) * witnessProbability C / 4) * quantileLoad C X record i ≤
      ∑ k, if genuinePass C X D record i k then ((record k).2.1.val : ℚ) else 0 := by
  let p := witnessProbability C
  let α := scoreThreshold C
  let h (i : I) : ℚ := quantileLoad C X record i
  let load (k : Fin s) : ℚ := (record k).2.1.val
  let genuine := genuinePass C X D record
  change ((s : ℚ) * p / 4) * h i ≤ ∑ k, if genuine i k then load k else 0
  by_cases hz : h i = 0
  · have hz' : ((s : ℚ) * p / 4) * h i = 0 := by rw [hz, mul_zero]
    refine hz'.trans_le ?_
    exact Finset.sum_nonneg fun k _ => by split <;> positivity
  let eligible := Finset.univ.filter fun k => (s : ℚ) * p / 2 ≤
    ∑ l, indicator (passes C X (record l) i ∧ (record k).2.1 ≤ (record l).2.1)
  have hform : quantileLoad C X record i = eligible.sup (fun k => (record k).2.1.val) := rfl
  have hne : eligible.Nonempty := by
    by_contra! hh
    apply hz
    change (quantileLoad C X record i : ℚ) = 0
    rw [hform, hh, Finset.sup_empty]
    rfl
  obtain ⟨k, hk, heq⟩ :=
    Finset.exists_mem_eq_sup eligible hne (fun k => (record k).2.1.val)
  have hEq : h i = load k := by
    change (quantileLoad C X record i : ℚ) = ((record k).2.1.val : ℚ)
    exact congrArg (fun n : ℕ => (n : ℚ)) (hform.trans heq)
  have hCount : (s : ℚ) * p / 2 ≤
      ∑ l, indicator (passes C X (record l) i ∧ h i ≤ load l) := by
    refine ((Finset.mem_filter.mp hk).2).trans_eq ?_
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg indicator
    rw [hEq]
    apply propext
    apply and_congr_right
    intro _
    change (record k).2.1.val ≤ (record l).2.1.val ↔
      ((record k).2.1.val : ℚ) ≤ ((record l).2.1.val : ℚ)
    exact (Nat.cast_le (α := ℚ)).symm
  have hsubset :
      (∑ l, indicator (passes C X (record l) i ∧ h i ≤ load l)) ≤
        (∑ l, indicator (genuine i l)) +
          ∑ l, indicator (passes C X (record l) i ∧
            |normalizedScore X D i (record l).1| < α / 4) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    by_cases hPass : passes C X (record l) i ∧ h i ≤ load l
    · by_cases ha : α / 4 ≤ |normalizedScore X D i (record l).1|
      · have hg : genuine i l := ⟨hPass.1, hPass.2, ha⟩
        simp [indicator, hPass, hg, not_lt_of_ge ha]
      · have hb := lt_of_not_ge ha
        have hNot : ¬ genuine i l := fun hg => ha hg.2.2
        simp [indicator, hPass, hNot, hb]
    · rw [indicator, if_neg hPass]
      exact add_nonneg (indicator_nonneg _) (indicator_nonneg _)
  have hG : (s : ℚ) * p / 4 ≤ ∑ k, indicator (genuine i k) := by
    have hf : (∑ l, indicator (passes C X (record l) i ∧
        |normalizedScore X D i (record l).1| < α / 4)) ≤ (s : ℚ) * p / 4 := hfalse
    linarith only [hsubset, hCount, hf]
  calc
    _ ≤ (∑ k, indicator (genuine i k)) * h i :=
      mul_le_mul_of_nonneg_right hG (by unfold h; positivity)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l _
      by_cases hg : genuine i l
      · rw [indicator, if_pos hg, one_mul, if_pos hg]
        exact hg.2.1
      · simp [indicator, hg]

/-- The same quantile charges the full range of observed loads. -/
theorem quantileLoad_sum {X H : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
    {C : ℚ} (hC : 1 ≤ C) (ht : (editCount X H : ℚ) ≤ C * order I)
    {q s : ℕ} (hs : 0 < s) (record : Fin s → RowDraw I q)
    (hload : ∀ k, (record k).2.1.val = rowEditCount X H (record k).1)
    (hpos : ∀ k, 0 < (record k).2.1.val)
    (hfalse : ∀ i, (∑ k, indicator (passes C X (record k) i ∧
        |normalizedScore X (difference X H) i (record k).1| < scoreThreshold C / 4)) ≤
          (s : ℚ) * witnessProbability C / 4) :
    ∑ i, (quantileLoad C X record i : ℚ) ≤
      64 * scoreConstant C * order I / (witnessProbability C * scoreThreshold C ^ 2) := by
  let D := difference X H
  let p := witnessProbability C
  let α := scoreThreshold C
  let h (i : I) : ℚ := quantileLoad C X record i
  let load (k : Fin s) : ℚ := (record k).2.1.val
  have hp : 0 < p := by unfold p witnessProbability witnessScale; positivity
  have hα : 0 < α := by unfold α scoreThreshold witnessScale; positivity
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  let genuine := genuinePass C X D record
  have hcharge (i : I) := quantile_charge record i (hfalse i)
  have hcost (k : Fin s) :
      (∑ i, if genuine i k then load k else 0) ≤
        16 * scoreConstant C * order I / α ^ 2 := by
    have hl : rowLoad D (record k).1 = load k := by
      rw [rowLoad_count hX]
      exact congrArg (fun n : ℕ => (n : ℚ)) (hload k).symm
    have hpos' : 0 < rowLoad D (record k).1 := by
      rw [hl]
      change (0 : ℚ) < ((record k).2.1.val : ℚ)
      exact Nat.cast_pos.mpr (hpos k)
    refine le_trans ?_ (draw_charge_bound hX hH hC ht (record k).1 hpos')
    rw [hl]
    apply Finset.sum_le_sum
    intro i _
    by_cases hg : genuine i k
    · simp [hg, hg.2.2, D, α]
    · simp [hg]; split <;> positivity
  have htotal := totalSampledLoad h load genuine hcharge hcost
  simp only [Fintype.card_fin] at htotal
  change (∑ i, h i) ≤ 64 * scoreConstant C * order I / (p * α ^ 2)
  have heq : (s : ℚ) * (16 * scoreConstant C * order I / α ^ 2) =
      ((s : ℚ) * p / 4) * (64 * scoreConstant C * order I / (p * α ^ 2)) := by
    field_simp [hp.ne', hα.ne'] <;> ring
  rw [heq] at htotal
  exact (mul_le_mul_iff_right₀ (by positivity)).mp htotal

/-- The row record provides computable upper bounds where the remainder needs them. -/
theorem exists_row_record {X H : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
    {C : ℚ} (hC : 1 ≤ C) (ht : 0 < editCount X H)
    (htC : (editCount X H : ℚ) ≤ C * order I)
    {q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hinner : 4 / ((q : ℝ) * ((scoreThreshold C : ℝ) / 4) ^ 2) ≤
      (witnessProbability C : ℝ) / 16)
    (houter : (2 * (Fintype.card I : ℝ)) *
      Real.exp (-(s : ℝ) * ((witnessProbability C : ℝ) / 8) ^ 2 / 4) < 1) :
    ∃ record : Fin s → RowDraw I q,
      (∀ i, needsRowBound C (difference X H) H i →
        rowLoad (difference X H) i ≤ inferredRowLoad C X record i) ∧
      (∑ i, inferredRowLoad C X record i) ≤ rowMassBound C * order I := by
  obtain ⟨record, hload, hgood, hfalse⟩ :=
    exists_passing_row_draws hX hH hC ht htC hq hs hinner houter
  have hp : 0 < witnessProbability C := by unfold witnessProbability witnessScale; positivity
  have hb : 0 < witnessScale C := by unfold witnessScale; positivity
  refine ⟨record, ?_, ?_⟩
  · intro i hi
    by_cases hsmall : gramLoad C X i < rowLoad (difference X H) i
    · have hr := quantileLoad_dominates record i
        (rowLoad (difference X H) i / (2 * witnessScale C)) hs hp (by
          refine (hgood i hi hsmall).trans (Finset.sum_le_sum ?_)
          intro k _
          unfold indicator
          split
          · rename_i h
            rw [ite_eq_left (And.intro h.1 h.2.1)]
          · split <;> norm_num)
      have := (div_le_iff₀ (by positivity : 0 < 2 * witnessScale C)).mp hr
      exact (this.trans_eq (mul_comm ..)).trans (le_max_right ..)
    · exact (le_of_not_gt hsmall).trans (le_max_left ..)
  · have hh := quantileLoad_sum hX hH hC htC hs record
      (fun k => (hload k).1) (fun k => (hload k).2.1) hfalse
    calc
      _ ≤ ∑ i, (gramLoad C X i + 2 * witnessScale C * quantileLoad C X record i) := by
        apply Finset.sum_le_sum
        intro i _
        unfold inferredRowLoad
        exact max_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (gramLoad_nonneg C X i))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine (add_le_add (gramLoad_sum hX hH hC htC)
          (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq ?_
        unfold rowMassBound
        ring

end

end ListRepair
