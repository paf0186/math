import ListRepair.LoadRecord

open Matrix
open scoped BigOperators

namespace ListRepair

noncomputable section

open Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

def predicted (X : Matrix I I ℚ) {m q s : ℕ} (record : SampleRecord I m q s) (i j : I) : Prop :=
  predictsEdit (order I) (X i j)
    ((gramError X * X) i j / 2 - cubicEstimate X record.1.val record.2.1 i j)

def marked (C : ℚ) (X : Matrix I I ℚ) {m q s : ℕ} (record : SampleRecord I m q s)
    (i j : I) : Prop :=
  predicted X record i j ∨ productMask (order I / 8)
    (inferredRowLoad C X record.2.2.1) (inferredRowLoad C Xᵀ record.2.2.2) i j

def erasures (C : ℚ) (X : Matrix I I ℚ) {m q s : ℕ} (record : SampleRecord I m q s) :
    I → I → Prop :=
  productMask (order I / 8) (fun i => 2 * rowCount (marked C X record) i)
    (fun j => 2 * columnCount (marked C X record) j)

def predictedSquare (X : Matrix I I ℚ) {m q s : ℕ} (record : SampleRecord I m q s) :
    Matrix I I ℚ :=
  fun i j => if predicted X record i j then -X i j else X i j

def markedBound (C : ℚ) : ℚ := C + 8 * C ^ 2 + 8 * rowMassBound C ^ 2

def erasureBudget (C : ℚ) : ℕ := ⌈32 * markedBound C ^ 2⌉₊ + 1

def admissible (C : ℚ) (X : Matrix I I ℚ) {m q s : ℕ} (record : SampleRecord I m q s) : Prop :=
  (∑ i, inferredRowLoad C X record.2.2.1 i) ≤ rowMassBound C * order I ∧
  (∑ j, inferredRowLoad C Xᵀ record.2.2.2 j) ≤ rowMassBound C * order I ∧
  size (marked C X record) ≤ markedBound C * order I ∧
  size (erasures C X record) ≤ erasureBudget C * order I

theorem predictedSquare_isSign (X : Matrix I I ℚ) (hx : ButsonTowers.IsSignMatrix X)
    {m q s : ℕ} (record : SampleRecord I m q s) :
    ButsonTowers.IsSignMatrix (predictedSquare X record) := by
  intro i j
  by_cases hp : predicted X record i j <;>
    rcases hx i j with hx' | hx' <;> simp [predictedSquare, hp, hx']

theorem sign_transpose {X : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X) :
    ButsonTowers.IsSignMatrix Xᵀ := fun i j => hX j i

theorem hadamard_transpose {H : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H) :
    ButsonTowers.IsHadamard Hᵀ := ⟨hH.1, sign_transpose hH.2.1, by
      simpa using columnGram hH⟩

theorem editCount_transpose (X H : Matrix I I ℚ) : editCount Xᵀ Hᵀ = editCount X H :=
  Fintype.card_congr
    { toFun := fun p => ⟨(p.val.2,p.val.1), p.property⟩
      invFun := fun p => ⟨(p.val.2,p.val.1), p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem difference_transpose (X H : Matrix I I ℚ) :
    difference Xᵀ Hᵀ = (difference X H)ᵀ := by rfl

/-- The predicted edit set has linear size whenever the cubic estimate is accurate. -/
theorem predicted_size {X H E : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
    {C : ℚ} (hC : 1 ≤ C) (ht : (editCount X H : ℚ) ≤ C * order I)
    (he : ∀ i j, |(X * (difference X H)ᵀ * X) i j - E i j| ≤ order I / 8) :
    size (fun i j => predictsEdit (order I) (X i j) ((gramError X * X) i j / 2 - E i j)) ≤
      (C + 8 * C ^ 2) * order I := by
  let D := difference X H
  let e (i j : I) := X i j ≠ H i j
  have hn : 0 < order I := by exact_mod_cast hH.1
  have hr (i : I) : rowLoad D i = rowCount e i := by simp [D, e, rowLoad_count hX, rowEditCount_eq]
  have hc (j : I) : colLoad D j = columnCount e j := colLoad_count hX j
  have hnv (i j : I) : D i j = 0 ∨ D i j = X i j := by
    simp only [D, difference]; split <;> simp
  have hcover := size_le_add (A := e)
    (B := productMask (order I / 8) (rowCount e) (columnCount e))
    (E := fun i j => predictsEdit (order I) (X i j) ((gramError X * X) i j / 2 - E i j))
    (fun i j hpred => by
      by_cases h : rowCount e i * columnCount e j < order I / 8
      · apply Or.inl
        have hh := (cubicRounding hH hX (split_difference hX hH.2.1) hnv he i j
          (by rw [hr, hc]; exact h)).mp hpred
        by_contra heq
        exact hh (if_pos heq)
      · exact Or.inr (le_of_not_gt h))
  have hs := productMask_size (by positivity : 0 < order I / 8)
    (rowCount_nonneg e) (columnCount_nonneg e)
  rw [sum_columnCount] at hs
  change (order I / 8) * _ ≤ size e * size e at hs
  have ht' : size e ≤ C * order I := by rwa [← editCount_eq_size]
  have hp : size (productMask (order I / 8) (rowCount e) (columnCount e)) ≤
      (8 * C ^ 2) * order I := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < order I / 8)).mp
    calc
      _ ≤ size e * size e := hs
      _ ≤ (C * order I) * (C * order I) :=
        mul_le_mul ht' ht' (Finset.sum_nonneg fun i _ => rowCount_nonneg e i) (by positivity)
      _ = (order I / 8) * ((8 * C ^ 2) * order I) := by ring
  exact hcover.trans ((add_le_add ht' hp).trans_eq (by ring))

/-- A good record exists for each positive-distance target and preserves it off a linear mask. -/
theorem exists_preserving_record {X H : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
    {C : ℚ} (hC : 1 ≤ C) (ht : 0 < editCount X H)
    (htC : (editCount X H : ℚ) ≤ C * order I)
    {m q s : ℕ} (hm : 0 < m) (hq : 0 < q) (hs : 0 < s)
    (hcubic : (2 * (Fintype.card I : ℝ) ^ 2) *
      Real.exp (-(m : ℝ) * (1 / (16 * (C : ℝ))) ^ 2 / 4) < 1)
    (hinner : 4 / ((q : ℝ) * ((scoreThreshold C : ℝ) / 4) ^ 2) ≤
      (witnessProbability C : ℝ) / 16)
    (houter : (2 * (Fintype.card I : ℝ)) *
      Real.exp (-(s : ℝ) * ((witnessProbability C : ℝ) / 8) ^ 2 / 4) < 1) :
    ∃ record : SampleRecord I m q s, admissible C X record ∧
      ∀ i j, ¬ erasures C X record i j → predictedSquare X record i j = H i j := by
  have hn : 0 < order I := by exact_mod_cast hH.1
  obtain ⟨a, ha⟩ := exists_cubic_record hX hC ht htC hm hcubic
  obtain ⟨rows, hrow, hrows⟩ := exists_row_record hX hH hC ht htC hq hs hinner houter
  have ht' : 0 < editCount Xᵀ Hᵀ := by simpa [editCount_transpose] using ht
  have htC' : (editCount Xᵀ Hᵀ : ℚ) ≤ C * order I := by
    simpa [editCount_transpose] using htC
  obtain ⟨cols, hcol, hcols⟩ :=
    exists_row_record (sign_transpose hX) (hadamard_transpose hH) hC ht' htC' hq hs hinner houter
  let record : SampleRecord I m q s :=
    (⟨editCount X H, Nat.lt_succ_of_le (editCount_le X H)⟩, fun k => (a k).val, rows, cols)
  let D := difference X H
  have hpred := predicted_size hX hH hC htC ha
  change size (predicted X record) ≤ _ at hpred
  have hrow0 := inferredRowLoad_nonneg C X rows
  have hcol0 := inferredRowLoad_nonneg C Xᵀ cols
  have hmark :
      size (productMask (order I / 8) (inferredRowLoad C X rows)
        (inferredRowLoad C Xᵀ cols)) ≤ (8 * rowMassBound C ^ 2) * order I := by
    have h := productMask_size (by positivity : 0 < order I / 8) hrow0 hcol0
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < order I / 8)).mp
    calc
      _ ≤ (∑ k, inferredRowLoad C X rows k) * (∑ k, inferredRowLoad C Xᵀ cols k) := h
      _ ≤ (rowMassBound C * order I) * (rowMassBound C * order I) :=
        mul_le_mul hrows hcols (Finset.sum_nonneg fun k _ => hcol0 k)
          ((Finset.sum_nonneg fun k _ => hrow0 k).trans hrows)
      _ = (order I / 8) * ((8 * rowMassBound C ^ 2) * order I) := by ring
  have hU : size (marked C X record) ≤ markedBound C * order I := by
    have h := size_le_add (E := marked C X record) (fun _ _ h => h)
    exact h.trans ((add_le_add hpred hmark).trans_eq (by unfold markedBound; ring))
  have hG : size (erasures C X record) ≤ erasureBudget C * order I := by
    have h := finalMask_size (by positivity : 0 < order I / 8) (marked C X record)
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < order I / 8)).mp
    have hu0 : 0 ≤ size (marked C X record) :=
      Finset.sum_nonneg fun i _ => rowCount_nonneg _ i
    have hBudget : 32 * markedBound C ^ 2 ≤ (erasureBudget C : ℚ) := by
      exact (Nat.le_ceil _).trans (by simp [erasureBudget])
    calc
      _ ≤ 4 * size (marked C X record) ^ 2 := h
      _ ≤ 4 * (markedBound C * order I) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hU 2) (by norm_num)
      _ = (order I / 8) * ((32 * markedBound C ^ 2) * order I) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBudget hn.le) (by positivity)
  refine ⟨record, ⟨hrows, hcols, hU, hG⟩, ?_⟩
  have hM : 0 < C * order I := by positivity
  refine preservesTarget hH hX hM (by rwa [← editCount_eq_size]) ha
    (inferredRowLoad C X rows) (inferredRowLoad C Xᵀ cols) ?_
  intro i j hR hL
  refine ⟨hrow i ⟨j, hR, hL⟩, ?_⟩
  change rowLoad (difference Xᵀ Hᵀ) j ≤ _
  apply hcol j
  refine ⟨i, ?_, ?_⟩
  · rw [difference_transpose]
    have htranspose : Dᵀ * Hᵀᵀ * Dᵀ = (D * Hᵀ * D)ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    change _ ≤ |(Dᵀ * Hᵀᵀ * Dᵀ) j i|
    rw [htranspose]
    exact hR
  · rw [difference_transpose]
    simpa [rowLoad, colLoad, mul_comm] using hL

end

end ListRepair
