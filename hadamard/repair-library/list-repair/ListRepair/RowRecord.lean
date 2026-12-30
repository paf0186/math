import ListRepair.RowBounds

open Matrix
open scoped BigOperators

namespace ListRepair

noncomputable section

open Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev EditedRow (X H : Matrix I I ℚ) := {k : I // 0 < rowEditCount X H k}

private abbrev TrueDraw (X H : Matrix I I ℚ) (q : ℕ) :=
  Σ k : EditedRow X H, Fin q → RowEdits X H k.val

private def TrueDraw.forget {X H : Matrix I I ℚ} {q : ℕ}
    (a : TrueDraw X H q) : RowDraw I q :=
  (a.1.val, ⟨rowEditCount X H a.1.val, Nat.lt_succ_of_le (rowEditCount_le X H _)⟩,
    fun l => (a.2 l).val)

private theorem rowScoreMean {X H : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (i k : I) :
    uniformMean (fun j : RowEdits X H k => ((X i j.val * X k j.val : ℚ) : ℝ)) =
      (normalizedScore X (difference X H) i k : ℝ) := by
  have hsum : (X * (difference X H)ᵀ) i k =
      ∑ j : RowEdits X H k, X i j.val * X k j.val := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, difference, mul_ite, mul_zero]
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => X k j ≠ H k j)
      (fun j => by simp) (fun j => X i j * X k j), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : X k j = H k j <;> simp [hj]
  simp [uniformMean, normalizedScore, hsum, rowLoad_count hX, rowEditCount]

private def realIndicator (p : Prop) : ℝ := if p then 1 else 0

private theorem cast_indicator (p : Prop) : (indicator p : ℝ) = realIndicator p := by
  by_cases h : p <;> simp [indicator, realIndicator, h]

set_option maxHeartbeats 800000 in
/-- Select all row draws simultaneously, using the exact size-biased row law and
the uniform law on edit coordinates conditional on the row. -/
theorem exists_passing_row_draws {X H : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
    {C : ℚ} (hC : 1 ≤ C) (ht : 0 < editCount X H)
    (htC : (editCount X H : ℚ) ≤ C * order I)
    {q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hinner : 4 / ((q : ℝ) * ((scoreThreshold C : ℝ) / 4) ^ 2) ≤
      (witnessProbability C : ℝ) / 16)
    (houter : (2 * (Fintype.card I : ℝ)) *
      Real.exp (-(s : ℝ) * ((witnessProbability C : ℝ) / 8) ^ 2 / 4) < 1) :
    ∃ record : Fin s → RowDraw I q,
      (∀ k, (record k).2.1.val = rowEditCount X H (record k).1 ∧
        0 < (record k).2.1.val ∧
        ∀ l, X (record k).1 ((record k).2.2 l) ≠ H (record k).1 ((record k).2.2 l)) ∧
      (∀ i, needsRowBound C (difference X H) H i →
        gramLoad C X i < rowLoad (difference X H) i →
        (s : ℚ) * witnessProbability C / 2 ≤
          ∑ k, indicator (passes C X (record k) i ∧
            rowLoad (difference X H) i / (2 * witnessScale C) ≤ (record k).2.1.val ∧
            scoreThreshold C ≤ |normalizedScore X (difference X H) i (record k).1|)) ∧
      (∀ i, (∑ k, indicator (passes C X (record k) i ∧
          |normalizedScore X (difference X H) i (record k).1| < scoreThreshold C / 4)) ≤
            (s : ℚ) * witnessProbability C / 4) := by
  let D := difference X H
  let p₀ : ℝ := ↑(witnessProbability C)
  let α : ℝ := ↑(scoreThreshold C)
  let t : ℝ := ↑(editCount X H)
  have ht' : 0 < t := by dsimp [t]; exact_mod_cast ht
  have hC' : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hα : 0 < α := by unfold α scoreThreshold witnessScale; push_cast; positivity
  have hp : 0 < p₀ := by unfold p₀ witnessProbability witnessScale; push_cast; positivity
  have hp' : p₀ ≤ 1 := by
    unfold p₀ witnessProbability witnessScale
    push_cast
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg ((C : ℝ) - 1)]
  let weight (k : EditedRow X H) : ℝ := rowEditCount X H k.val / t
  have hweight (k : EditedRow X H) : 0 ≤ weight k := by unfold weight; positivity
  have hweights : ∑ k, weight k = 1 := by
    have hh : (∑ k : I, (rowEditCount X H k : ℚ)) = editCount X H := by
      simp [rowEditCount_eq, editCount_eq_size, size]
    have hh' : (∑ k : I, (rowEditCount X H k : ℝ)) = t := by dsimp [t]; exact_mod_cast hh
    have hsub : (∑ k : EditedRow X H, (rowEditCount X H k.val : ℝ)) =
        ∑ k : I, (rowEditCount X H k : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 < rowEditCount X H k)]
      rw [show (∑ k ∈ Finset.univ.filter (fun k => ¬0 < rowEditCount X H k),
        (rowEditCount X H k : ℝ)) = 0 by
          apply Finset.sum_eq_zero
          intro k hk
          have hz := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hk).2
          simp [hz], add_zero]
      exact (Finset.sum_subtype (Finset.univ.filter fun k : I => 0 < rowEditCount X H k)
        (fun k => by simp) (fun k => (rowEditCount X H k : ℝ))).symm
    unfold weight
    rw [← Finset.sum_div, hsub, hh', div_self ht'.ne']
  let μ (a : TrueDraw X H q) : ℝ := weight a.1 / Fintype.card (Fin q → RowEdits X H a.1.val)
  have hμ (a : TrueDraw X H q) : 0 ≤ μ a := div_nonneg (hweight _) (by positivity)
  have hn (k : EditedRow X H) : Nonempty (RowEdits X H k.val) :=
    Fintype.card_pos_iff.mp k.property
  have hsum (P : TrueDraw X H q → Prop) :
      (∑ a, μ a * realIndicator (P a)) =
        ∑ k, weight k * uniformMean (fun z => realIndicator (P ⟨k,z⟩)) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    simp only [μ, uniformMean]
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hμmass : ∑ a, μ a = 1 := by
    have h := hsum (fun _ => True)
    simp only [realIndicator, if_true, mul_one] at h
    refine h.trans (Eq.trans ?_ hweights)
    apply Finset.sum_congr rfl
    intro k _
    letI := hn k
    rw [uniformMean_one, mul_one]
  let bad (i : I) (a : TrueDraw X H q) : Prop :=
    α / 4 ≤ |(drawEstimate X a.forget i : ℝ) - (normalizedScore X D i a.1.val : ℝ)|
  have hbad (i : I) (k : EditedRow X H) :
      uniformMean (fun z => realIndicator (bad i ⟨k,z⟩)) ≤ p₀ / 16 := by
    letI := hn k
    have h := inner_record_tail (A := RowEdits X H k.val)
      (fun j => ((X i j.val * X k.val j.val : ℚ) : ℝ))
      (fun j => by
        rw [← Rat.cast_abs, abs_mul, sign_abs hX, sign_abs hX]
        norm_num) q hq (α / 4) (by positivity)
    rw [rowScoreMean hX] at h
    have heq :
        (fun z : Fin q → RowEdits X H k.val => realIndicator (bad i ⟨k,z⟩)) =
        (fun z => if α / 4 ≤ |(∑ l, ((X i (z l).val * X k.val (z l).val : ℚ) : ℝ)) / q -
          (normalizedScore X D i k.val : ℝ)| then 1 else 0) := by
      funext z
      simp [bad, drawEstimate, TrueDraw.forget, realIndicator]
    rw [heq]
    exact h.trans hinner
  let falsePass (i : I) (a : TrueDraw X H q) : Prop :=
    passes C X a.forget i ∧ |normalizedScore X D i a.1.val| < scoreThreshold C / 4
  let goodRow (i k : I) : Prop :=
    rowLoad D i / (2 * witnessScale C) ≤ rowLoad D k ∧
      scoreThreshold C ≤ |normalizedScore X D i k|
  let passingWitness (i : I) (a : TrueDraw X H q) : Prop :=
    goodRow i a.1.val ∧ passes C X a.forget i
  have hfalse (i : I) : (∑ a, μ a * realIndicator (falsePass i a)) ≤ p₀ / 16 := by
    rw [hsum, ← one_mul (p₀ / 16), ← hweights, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (hweight k)
    apply le_trans _ (hbad i k)
    apply uniformMean_mono
    intro z
    by_cases hf : falsePass i ⟨k,z⟩
    · have hPass : α / 2 ≤ |(drawEstimate X (TrueDraw.forget ⟨k,z⟩) i : ℝ)| := by
        have h := hf.1
        unfold passes at h
        dsimp [α]; exact_mod_cast h
      have hLow : |(normalizedScore X D i k.val : ℝ)| < α / 4 := by dsimp [α]; exact_mod_cast hf.2
      have ha := abs_sub_le (drawEstimate X (TrueDraw.forget ⟨k,z⟩) i : ℝ)
        (normalizedScore X D i k.val : ℝ) 0
      simp only [sub_zero] at ha
      have hb : bad i ⟨k,z⟩ := by unfold bad; dsimp; linarith
      simp [realIndicator, hf, hb]
    · simp [realIndicator, hf]; split <;> norm_num
  have hgood (i : I) (hne : needsRowBound C D H i) (hsmall : gramLoad C X i < rowLoad D i) :
      p₀ ≤ ∑ k, weight k * realIndicator (goodRow i k.val) := by
    have h := row_witness_probability hX hH hC htC i hne hsmall
    have h' : p₀ * t ≤ ∑ k : I, if goodRow i k then (rowEditCount X H k : ℝ) else 0 := by
      dsimp only at h
      simp only [rowLoad_count hX] at h
      dsimp [p₀, t, goodRow, D]
      simp only [rowLoad_count hX]
      exact_mod_cast (show witnessProbability C * (editCount X H : ℚ) ≤ _ from h)
    have hh : (∑ k : I, if goodRow i k then (rowEditCount X H k : ℝ) else 0) =
        ∑ k : EditedRow X H, if goodRow i k.val then (rowEditCount X H k.val : ℝ) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 0 < rowEditCount X H k)]
      rw [show (∑ k ∈ Finset.univ.filter (fun k => ¬0 < rowEditCount X H k),
        if goodRow i k then (rowEditCount X H k : ℝ) else 0) = 0 by
          apply Finset.sum_eq_zero
          intro k hk
          simp [Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hk).2], add_zero]
      exact Finset.sum_subtype (Finset.univ.filter fun k : I => 0 < rowEditCount X H k)
        (fun k => by simp) (fun k => if goodRow i k then (rowEditCount X H k : ℝ) else 0)
    apply (mul_le_mul_iff_left₀ ht').mp
    refine h'.trans ?_
    rw [Finset.sum_mul, hh]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : goodRow i k.val <;> simp [realIndicator, weight, h, ht'.ne']
  have hsuccess (i : I) (hne : needsRowBound C D H i) (hsmall : gramLoad C X i < rowLoad D i) :
      p₀ * (1 - p₀ / 16) ≤ ∑ a, μ a * realIndicator (passingWitness i a) := by
    rw [hsum]
    refine (mul_le_mul_of_nonneg_right (hgood i hne hsmall) (by linarith)).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hweight k)
    by_cases hgoodk : goodRow i k.val
    · rw [realIndicator, if_pos hgoodk, one_mul]
      letI := hn k
      have hh := hbad i k
      have hb :
          uniformMean (fun z => (1 : ℝ) + (-1) * realIndicator (bad i ⟨k,z⟩)) ≤
            uniformMean (fun z => realIndicator (passingWitness i ⟨k,z⟩)) := by
        apply uniformMean_mono
        intro z
        by_cases hz : bad i ⟨k,z⟩
        · simp [realIndicator, hz]; split <;> norm_num
        · have hLarge : α ≤ |(normalizedScore X D i k.val : ℝ)| := by
            dsimp [α]; exact_mod_cast hgoodk.2
          have hClose :
              |(drawEstimate X (TrueDraw.forget ⟨k,z⟩) i : ℝ) -
                (normalizedScore X D i k.val : ℝ)| < α / 4 := lt_of_not_ge hz
          have hTri := abs_sub_le (normalizedScore X D i k.val : ℝ)
            (drawEstimate X (TrueDraw.forget ⟨k,z⟩) i : ℝ) 0
          simp only [sub_zero, abs_sub_comm] at hTri
          have hPass : α / 2 ≤ |(drawEstimate X (TrueDraw.forget ⟨k,z⟩) i : ℝ)| := by
            linarith [abs_sub_comm (normalizedScore X D i k.val : ℝ)
              (drawEstimate X (TrueDraw.forget ⟨k,z⟩) i : ℝ)]
          have hpass : passingWitness i ⟨k,z⟩ :=
            ⟨hgoodk, by unfold passes; dsimp [α] at hPass; exact_mod_cast hPass⟩
          simp [realIndicator, hz, hpass]
      rw [uniformMean_add, uniformMean_one, uniformMean_mul] at hb
      linarith
    · simp [realIndicator, hgoodk, passingWitness, uniformMean]
  let event : I ⊕ I → TrueDraw X H q → Prop :=
    Sum.elim (fun i a => ¬passingWitness i a) falsePass
  obtain ⟨record, hrecord⟩ := exists_event_record μ hμ hμmass event s (p₀ / 8)
    (by positivity) (by linarith) (by simpa [p₀, Fintype.card_sum, two_mul] using houter)
  refine ⟨fun k => (record k).forget, ?_, ?_, ?_⟩
  · intro k
    exact ⟨rfl, (record k).1.property, fun l => ((record k).2 l).property⟩
  · intro i hneed hsmall
    have hh := hrecord (Sum.inl i)
    change (∑ k, realIndicator (¬passingWitness i (record k))) <
      (s : ℝ) * ((∑ a, μ a * realIndicator (¬passingWitness i a)) + p₀ / 8) at hh
    have hcompl (a : TrueDraw X H q) :
        realIndicator (¬passingWitness i a) = 1 - realIndicator (passingWitness i a) := by
      by_cases h : passingWitness i a <;> simp [realIndicator, h]
    simp only [hcompl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, hμmass] at hh
    have hlo := hsuccess i hneed hsmall
    have hp₁ : p₀ * (1 - p₀ / 16) - p₀ / 8 ≥ p₀ / 2 := by nlinarith
    have hs' : (0 : ℝ) ≤ s := by positivity
    have hcnt : (s : ℝ) * p₀ / 2 ≤ ∑ k, realIndicator (passingWitness i (record k)) := by
      nlinarith only [hh, mul_le_mul_of_nonneg_left hlo hs',
        mul_le_mul_of_nonneg_left hp₁ hs']
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    simp only [cast_indicator]
    apply hcnt.trans
    apply Finset.sum_le_sum
    intro k _
    by_cases h : passingWitness i (record k)
    · have hk : ((record k).forget.2.1.val : ℚ) = rowLoad D (record k).1.val := by
        rw [rowLoad_count hX]
        rfl
      have hb : rowLoad D i / (2 * witnessScale C) ≤ ((record k).forget.2.1.val : ℚ) := by
        rw [hk]
        exact h.1.1
      have hscore : scoreThreshold C ≤ |normalizedScore X D i (record k).forget.1| :=
        h.1.2
      rw [realIndicator, ite_eq_left h, realIndicator,
        ite_eq_left (And.intro h.2 (And.intro hb hscore))]
    · rw [realIndicator, if_neg h, realIndicator]
      split <;> norm_num
  · intro i
    have hh := hrecord (Sum.inr i)
    change (∑ k, realIndicator (falsePass i (record k))) <
      (s : ℝ) * ((∑ a, μ a * realIndicator (falsePass i a)) + p₀ / 8) at hh
    have hlt : (∑ k, realIndicator (falsePass i (record k))) ≤ (s : ℝ) * p₀ / 4 := by
      nlinarith only [hh, mul_le_mul_of_nonneg_left (hfalse i) (by positivity : (0 : ℝ) ≤ s),
        mul_nonneg (by positivity : (0 : ℝ) ≤ s) hp.le]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    simpa [falsePass, TrueDraw.forget, cast_indicator, p₀, D] using hlt

end

end ListRepair
