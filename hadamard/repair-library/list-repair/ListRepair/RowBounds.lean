import ListRepair.CubicRecord
import ListRepair.Scores
import ListRepair.Witness

open Matrix
open scoped BigOperators

namespace ListRepair

noncomputable section

open Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

def witnessScale (C : ℚ) : ℚ := 128 * C
def witnessProbability (C : ℚ) : ℚ := 1 / (128 * witnessScale C * C)
def scoreThreshold (C : ℚ) : ℚ := 1 / (32 * C * witnessScale C)
def scoreConstant (C : ℚ) : ℚ := 2 + 8 * C

def gramLoad (C : ℚ) (X : Matrix I I ℚ) (i : I) : ℚ :=
  (64 * witnessScale C ^ 2) * (∑ k, gramError X i k ^ 2) / order I

def needsRowBound (C : ℚ) (D H : Matrix I I ℚ) (i : I) : Prop :=
  ∃ j, order I / 8 ≤ |(D * Hᵀ * D) i j| ∧
    rowLoad D i * colLoad D j ≤ 4 * (C * order I)

def normalizedScore (X D : Matrix I I ℚ) (i k : I) : ℚ :=
  (X * Dᵀ) i k / rowLoad D k

theorem gramLoad_nonneg (C : ℚ) (X : Matrix I I ℚ) (i : I) : 0 ≤ gramLoad C X i := by
  unfold gramLoad
  positivity

theorem mul_transpose_abs_row {X D : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X)
    (i k : I) : |(X * Dᵀ) i k| ≤ rowLoad D k := by
  simpa [Matrix.mul_apply, sign_abs hX, abs_mul, rowLoad] using
    Finset.abs_sum_le_sum_abs (fun j => X i j * D k j) Finset.univ

theorem gramLoad_sum {X H : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
    {C : ℚ} (hC : 1 ≤ C) (ht : (editCount X H : ℚ) ≤ C * order I) :
    ∑ i, gramLoad C X i ≤
      (64 * witnessScale C ^ 2 * (8 * (1 + scoreConstant C) * C)) * order I := by
  have hn : 0 < order I := by exact_mod_cast hH.1
  have h := gramEnergy hH (split_difference hX hH.2.1)
  rw [energyDifference hX, ← editCount_eq_size] at h
  have h₁ : 3 * order I + 8 * (editCount X H : ℚ) ≤ (1 + scoreConstant C) * order I := by
    unfold scoreConstant
    linarith
  have h₂ := mul_le_mul h₁ ht (by positivity) (by unfold scoreConstant; positivity)
  unfold gramLoad
  rw [← Finset.sum_div, ← Finset.mul_sum]
  change (64 * witnessScale C ^ 2) * energy (gramError X) / _ ≤ _
  apply (div_le_iff₀ hn).2
  have h₃ : energy (gramError X) ≤ 8 * ((1 + scoreConstant C) * order I * (C * order I)) := by
    exact h.trans (by simpa only [← mul_assoc] using
      mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℚ) ≤ 8))
  calc
    _ ≤ (64 * witnessScale C ^ 2) * (8 * ((1 + scoreConstant C) * order I * (C * order I))) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = _ := by ring

theorem row_witness_probability {X H : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
    {C : ℚ} (hC : 1 ≤ C) (ht : (editCount X H : ℚ) ≤ C * order I)
    (i : I) (hneed : needsRowBound C (difference X H) H i)
    (hsmall : gramLoad C X i < rowLoad (difference X H) i) :
    let D := difference X H
    witnessProbability C * (editCount X H : ℚ) ≤
      ∑ k, if rowLoad D i / (2 * witnessScale C) ≤ rowLoad D k ∧
        scoreThreshold C ≤ |normalizedScore X D i k| then rowLoad D k else 0 := by
  dsimp only
  let D := difference X H
  let b := witnessScale C
  let r := rowLoad D i
  have h0C : 0 < C := by linarith
  have hb : 0 < b := by unfold b witnessScale; positivity
  have hn : 0 < order I := by exact_mod_cast hH.1
  have hr : 0 < r := (gramLoad_nonneg C X i).trans_lt hsmall
  obtain ⟨j, hlarge, hmiddle⟩ := hneed
  let S := D * Hᵀ
  let A := gramError X
  have hgram (k : I) : A i k = 2 * (S i k + (X * Dᵀ) i k) := by
    have h := congrArg (fun M : Matrix I I ℚ => M i k)
      (gramError_eq hH (split_difference hX hH.2.1))
    simp only [A, S, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply] at h ⊢
    linarith
  have hs (k : I) : |S i k| ≤ r := by
    simpa [S, r, Matrix.mul_apply, sign_abs hH.2.1, abs_mul, rowLoad] using
      Finset.abs_sum_le_sum_abs (fun l => D i l * H k l) Finset.univ
  have hz (k : I) : |D k j| ≤ 1 := by
    rw [difference_abs hX]
    unfold indicator
    split <;> norm_num
  have htotal : ∑ k, rowLoad D k ≤ C * order I := by
    simpa [D, rowLoad_count hX, rowEditCount_eq, size, editCount_eq_size] using ht
  have hcol : (r / b) * (∑ k, |D k j|) ≤ order I / 32 := by
    change r / b * colLoad D j ≤ _
    have hh : 4 * (C * order I) / b = order I / 32 := by
      unfold b witnessScale
      field_simp
      <;> ring
    rw [← hh, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmiddle hb.le
  have hA : (b ^ 2 / r) * (∑ k, A i k ^ 2) ≤ order I / 64 := by
    change (64 * b ^ 2) * (∑ k, A i k ^ 2) / order I < r at hsmall
    have h := (div_lt_iff₀ hn).mp hsmall
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 64)).mpr
    apply (mul_le_mul_iff_right₀ hr).mp
    calc
      _ = (64 * b ^ 2) * (∑ k, A i k ^ 2) := by field_simp
      _ ≤ _ := h.le
  have hmass := witnessMass h0C hb hr (rowLoad D) (S i) (A i) (fun k => D k j)
    (fun k => Finset.sum_nonneg fun _ _ => abs_nonneg _) hs hz
    (fun k => by
      rw [show A i k / 2 - S i k = (X * Dᵀ) i k by linarith [hgram k]]
      exact mul_transpose_abs_row hX i k)
    htotal hcol hA (by change _ ≤ |(S * D) i j| at hlarge; simpa only [Matrix.mul_apply] using hlarge)
  have hGood (k : I) (hw : isWitness C b r (rowLoad D k) (S i k) (A i k)) :
      r / (2 * b) ≤ rowLoad D k ∧
        scoreThreshold C ≤ |normalizedScore X D i k| := by
    obtain ⟨ho, hk, hmax⟩ :=
      witnessSignal hb (mul_transpose_abs_row hX i k) (hgram k) hw
    have hk' : 0 < rowLoad D k := (by positivity : 0 < r / (2 * b)).trans_le hk
    refine ⟨hk, ?_⟩
    rw [normalizedScore, abs_div, abs_of_pos hk']
    apply (le_div_iff₀ hk').mpr
    have ha : scoreThreshold C * (16 * C * r) = r / (2 * b) := by
      unfold scoreThreshold b
      field_simp [ne_of_gt h0C, ne_of_gt (show 0 < witnessScale C by exact hb)]
      <;> ring
    exact (mul_le_mul_of_nonneg_left hmax (by unfold scoreThreshold witnessScale; positivity)).trans
      (ha.le.trans ho)
  have hsum :
      (∑ k, if isWitness C b r (rowLoad D k) (S i k) (A i k) then rowLoad D k else 0) ≤
      ∑ k, if r / (2 * b) ≤ rowLoad D k ∧
        scoreThreshold C ≤ |normalizedScore X D i k| then rowLoad D k else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hw : isWitness C b r (rowLoad D k) (S i k) (A i k)
    · simp [hw, hGood k hw]
    · simp [hw]
      split
      · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · exact le_rfl
  have hp : 0 ≤ witnessProbability C := by unfold witnessProbability witnessScale; positivity
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * b)).mp
  calc
    _ ≤ (2 * b) * (witnessProbability C * (C * order I)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hp) (by positivity)
    _ = order I / 64 := by
      unfold witnessProbability b
      field_simp [ne_of_gt h0C, ne_of_gt (show 0 < witnessScale C by exact hb)]
      <;> ring
    _ ≤ _ := hmass.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- A recorded draw uses one row, its load and the sampled columns in that row. -/
abbrev RowDraw (I : Type*) [Fintype I] (q : ℕ) :=
  I × Fin (Fintype.card I + 1) × (Fin q → I)

/-- All records are enumerated, including repeated coordinates and arbitrary recorded loads. -/
abbrev SampleRecord (I : Type*) [Fintype I] (m q s : ℕ) :=
  Fin (Fintype.card I ^ 2 + 1) × (Fin m → I × I) ×
    (Fin s → RowDraw I q) × (Fin s → RowDraw I q)

def drawEstimate (X : Matrix I I ℚ) {q : ℕ} (a : RowDraw I q) (i : I) : ℚ :=
  (∑ l, X i (a.2.2 l) * X a.1 (a.2.2 l)) / q

def passes (C : ℚ) (X : Matrix I I ℚ) {q : ℕ} (a : RowDraw I q) (i : I) : Prop :=
  scoreThreshold C / 2 ≤ |drawEstimate X a i|

/-- Largest observed load with the requisite number of passing draws. -/
def quantileLoad (C : ℚ) (X : Matrix I I ℚ) {q s : ℕ} (record : Fin s → RowDraw I q)
    (i : I) : ℕ :=
  (Finset.univ.filter fun k => (s : ℚ) * witnessProbability C / 2 ≤
    ∑ l, indicator (passes C X (record l) i ∧ (record k).2.1 ≤ (record l).2.1)).sup
      (fun k => (record k).2.1.val)

def inferredRowLoad (C : ℚ) (X : Matrix I I ℚ) {q s : ℕ} (record : Fin s → RowDraw I q)
    (i : I) : ℚ :=
  max (gramLoad C X i) (2 * witnessScale C * quantileLoad C X record i)

def rowMassBound (C : ℚ) : ℚ :=
  64 * witnessScale C ^ 2 * (8 * (1 + scoreConstant C) * C) +
    2 * witnessScale C * (64 * scoreConstant C / (witnessProbability C * scoreThreshold C ^ 2))

theorem quantileLoad_dominates {C : ℚ} {X : Matrix I I ℚ} {q s : ℕ}
    (record : Fin s → RowDraw I q) (i : I) (floor : ℚ) (hs : 0 < s)
    (hp : 0 < witnessProbability C)
    (hw : (s : ℚ) * witnessProbability C / 2 ≤
      ∑ k, indicator (passes C X (record k) i ∧ floor ≤ (record k).2.1.val)) :
    floor ≤ quantileLoad C X record i := by
  let good := Finset.univ.filter fun k => passes C X (record k) i ∧
    floor ≤ ((record k).2.1.val : ℚ)
  have hg : good.Nonempty := by
    by_contra! h
    have hz (k : Fin s) : ¬ (passes C X (record k) i ∧ floor ≤ ((record k).2.1.val : ℚ)) := by
      intro hk
      have hm : k ∈ good := by simp [good, hk]
      simp [h] at hm
    have hp' : (0 : ℚ) < (s : ℚ) * witnessProbability C / 2 := by positivity
    simp [indicator, hz] at hw
    linarith
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hg (fun k => (record k).2.1)
  have hbound : (s : ℚ) * witnessProbability C / 2 ≤
      ∑ l, indicator (passes C X (record l) i ∧ (record k).2.1 ≤ (record l).2.1) := by
    apply hw.trans
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : passes C X (record l) i ∧ floor ≤ ((record l).2.1.val : ℚ)
    · have hm : l ∈ good := by simp [good, hl]
      have hj : (record k).2.1 ≤ (record l).2.1 := hmin ▸ Finset.inf'_le _ hm
      simp [indicator, hl, hj]
    · rw [indicator, if_neg hl]
      exact indicator_nonneg _
  refine (Finset.mem_filter.mp hk).2.2.trans ?_
  exact_mod_cast Finset.le_sup (f := fun k => (record k).2.1.val) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hbound⟩)

end

end ListRepair
