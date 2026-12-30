import ListRepair.Algebra

open Matrix
open scoped BigOperators

namespace ListRepair

variable {I : Type*} [Fintype I]

open Classical

noncomputable def indicator (p : Prop) : ℚ := if p then 1 else 0

noncomputable def rowCount (E : I → I → Prop) (i : I) : ℚ :=
  ∑ j, indicator (E i j)

noncomputable def columnCount (E : I → I → Prop) (j : I) : ℚ :=
  ∑ i, indicator (E i j)

noncomputable def size (E : I → I → Prop) : ℚ := ∑ i, rowCount E i

theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  by_cases h : p <;> simp [indicator, h]

theorem rowCount_nonneg (E : I → I → Prop) (i : I) : 0 ≤ rowCount E i :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg _

theorem columnCount_nonneg (E : I → I → Prop) (j : I) : 0 ≤ columnCount E j :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg _

theorem sum_columnCount (E : I → I → Prop) : ∑ j, columnCount E j = size E := by
  simp only [columnCount, size, rowCount]
  exact Finset.sum_comm

def productMask (threshold : ℚ) (a b : I → ℚ) (i j : I) : Prop :=
  threshold ≤ a i * b j

theorem productMask_size {threshold : ℚ} (ht : 0 < threshold) {a b : I → ℚ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    threshold * size (productMask threshold a b) ≤ (∑ i, a i) * (∑ j, b j) := by
  simp only [size, rowCount]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : productMask threshold a b i j
  · rw [indicator, if_pos h, mul_one]
    exact h
  · simpa [indicator, h] using mul_nonneg (ha i) (hb j)

theorem size_le_add {A B E : I → I → Prop} (h : ∀ i j, E i j → A i j ∨ B i j) :
    size E ≤ size A + size B := by
  simp only [size, rowCount, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases he : E i j
  · rcases h i j he with ha | hb
    · simpa [indicator, he, ha] using indicator_nonneg (B i j)
    · simpa [indicator, he, hb] using indicator_nonneg (A i j)
  · simpa [indicator, he] using add_nonneg (indicator_nonneg (A i j))
      (indicator_nonneg (B i j))

theorem finalMask_size {threshold : ℚ} (ht : 0 < threshold) (U : I → I → Prop) :
    threshold * size (productMask threshold
      (fun i => 2 * rowCount U i) (fun j => 2 * columnCount U j)) ≤ 4 * size U ^ 2 := by
  have hs := productMask_size ht
    (fun i => mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (rowCount_nonneg U i))
    (fun j => mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (columnCount_nonneg U j))
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_columnCount] at hs
  change _ ≤ (2 * size U) * (2 * size U) at hs
  convert hs using 1
  ring

theorem localCoverage {E U : I → I → Prop} {M : ℚ} (hM : 0 < M)
    (ht : size E ≤ M)
    (hc : ∀ i j, E i j → rowCount E i * columnCount E j ≤ 4 * M → U i j) :
    (∀ i, 3 * rowCount E i ≤ 4 * rowCount U i) ∧
      (∀ j, 3 * columnCount E j ≤ 4 * columnCount U j) := by
  have hcell (i j : I) :
      (4 * M) * indicator (E i j) ≤
        (4 * M) * indicator (U i j) + rowCount E i * columnCount E j := by
    have hp := mul_nonneg (rowCount_nonneg E i) (columnCount_nonneg E j)
    by_cases he : E i j <;> by_cases hu : U i j
    · simp [indicator, he, hu, hp]
    · have hg : 4 * M < rowCount E i * columnCount E j :=
        lt_of_not_ge fun h => hu (hc i j he h)
      simpa [indicator, he, hu] using hg.le
    · simp only [indicator, he, hu, if_false, if_true, mul_zero, mul_one]
      linarith
    · simp [indicator, he, hu, hp]
  constructor
  · intro i
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcell i j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_columnCount] at hs
    change 4 * M * rowCount E i ≤ 4 * M * rowCount U i + rowCount E i * size E at hs
    have hh := mul_le_mul_of_nonneg_left ht (rowCount_nonneg E i)
    apply (mul_le_mul_iff_right₀ hM).mp
    nlinarith only [hs, hh]
  · intro j
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcell i j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at hs
    change 4 * M * columnCount E j ≤
      4 * M * columnCount U j + size E * columnCount E j at hs
    have hh := mul_le_mul_of_nonneg_right ht (columnCount_nonneg E j)
    apply (mul_le_mul_iff_right₀ hM).mp
    nlinarith only [hs, hh]

theorem finalMask {E P : I → I → Prop} {a b : I → ℚ} {threshold M : ℚ}
    (hM : 0 < M) (ht : size E ≤ M)
    (hlow : ∀ i j, rowCount E i * columnCount E j < threshold → (P i j ↔ E i j))
    (hmiddle : ∀ i j, E i j → ¬ P i j → threshold ≤ rowCount E i * columnCount E j →
      rowCount E i * columnCount E j ≤ 4 * M →
      rowCount E i ≤ a i ∧ columnCount E j ≤ b j) :
    let U := fun i j => P i j ∨ productMask threshold a b i j
    let G := productMask threshold (fun i => 2 * rowCount U i) (fun j => 2 * columnCount U j)
    ∀ i j, ¬ G i j → (P i j ↔ E i j) := by
  dsimp only
  let U := fun i j => P i j ∨ productMask threshold a b i j
  have hU : ∀ i j, E i j → rowCount E i * columnCount E j ≤ 4 * M → U i j := by
    intro i j he hhigh
    by_cases h : rowCount E i * columnCount E j < threshold
    · exact Or.inl ((hlow i j h).mpr he)
    · by_cases hpred : P i j
      · exact Or.inl hpred
      · obtain ⟨ha, hb⟩ := hmiddle i j he hpred (le_of_not_gt h) hhigh
        exact Or.inr ((le_of_not_gt h).trans
          (mul_le_mul ha hb (columnCount_nonneg E j) ((rowCount_nonneg E i).trans ha)))
  obtain ⟨hr, hc⟩ := localCoverage hM ht hU
  intro i j hg
  apply hlow
  have hri : rowCount E i ≤ 2 * rowCount U i := by
    linarith [hr i, rowCount_nonneg E i]
  have hcj : columnCount E j ≤ 2 * columnCount U j := by
    linarith [hc j, columnCount_nonneg E j]
  have hp := mul_le_mul hri hcj (columnCount_nonneg E j)
    ((rowCount_nonneg E i).trans hri)
  exact hp.trans_lt (lt_of_not_ge hg)

theorem difference_abs [DecidableEq I] {X H : Matrix I I ℚ}
    (hs : ButsonTowers.IsSignMatrix X) (i j : I) :
    |difference X H i j| = indicator (X i j ≠ H i j) := by
  by_cases he : X i j = H i j
  · simp [difference, indicator, he]
  · have hne : X i j ≠ H i j := he
    rw [difference, if_neg he, indicator, if_pos hne]
    rcases hs i j with h | h <;> simp [h]

theorem preservesTarget [DecidableEq I] {X H E : Matrix I I ℚ} {M : ℚ}
    (hH : ButsonTowers.IsHadamard H) (hX : ButsonTowers.IsSignMatrix X)
    (hM : 0 < M) (ht : size (fun i j => X i j ≠ H i j) ≤ M)
    (he : ∀ i j, |(X * (difference X H)ᵀ * X) i j - E i j| ≤ order I / 8)
    (a b : I → ℚ)
    (hmiddle : ∀ i j,
      order I / 8 ≤ |((difference X H) * Hᵀ * (difference X H)) i j| →
      rowLoad (difference X H) i * colLoad (difference X H) j ≤ 4 * M →
      rowLoad (difference X H) i ≤ a i ∧ colLoad (difference X H) j ≤ b j) :
    let P := fun i j => predictsEdit (order I) (X i j) ((gramError X * X) i j / 2 - E i j)
    let U := fun i j => P i j ∨ productMask (order I / 8) a b i j
    let G := productMask (order I / 8)
      (fun i => 2 * rowCount U i) (fun j => 2 * columnCount U j)
    ∀ i j, ¬ G i j → (if P i j then -X i j else X i j) = H i j := by
  dsimp only
  have hr (i : I) : rowLoad (difference X H) i = rowCount (fun i j => X i j ≠ H i j) i := by
    simp only [rowLoad, rowCount, difference_abs hX]
  have hc (j : I) : colLoad (difference X H) j = columnCount (fun i j => X i j ≠ H i j) j := by
    simp only [colLoad, columnCount, difference_abs hX]
  let P := fun i j => predictsEdit (order I) (X i j) ((gramError X * X) i j / 2 - E i j)
  have hv (i j : I) : difference X H i j = 0 ∨ difference X H i j = X i j := by
    unfold difference
    split <;> simp
  have hlow (i j : I) (hl : rowLoad (difference X H) i * colLoad (difference X H) j < order I / 8) :
      P i j ↔ X i j ≠ H i j := by
    have h := cubicRounding hH hX (split_difference hX hH.2.1) hv he i j hl
    change P i j ↔ _ at h
    rw [h]
    by_cases hq : X i j = H i j
    · simp [difference, hq]
    · have hx0 : X i j ≠ 0 := by rcases hX i j with hh | hh <;> simp [hh]
      simp [difference, hq, hx0]
  have hbounds (i j : I) (hne : X i j ≠ H i j) (hp : ¬ P i j)
      (_ : order I / 8 ≤ rowLoad (difference X H) i * colLoad (difference X H) j)
      (hupper : rowLoad (difference X H) i * colLoad (difference X H) j ≤ 4 * M) :
      rowLoad (difference X H) i ≤ a i ∧ colLoad (difference X H) j ≤ b j := by
    apply hmiddle i j _ hupper
    apply le_of_not_gt
    intro hsmall
    have hn : 0 < order I := by exact_mod_cast hH.1
    have hid := congrArg (fun N : Matrix I I ℚ => N i j)
      (cubicIdentity hH (split_difference hX hH.2.1))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hid
    have hscore :
        (gramError X * X) i j / 2 - E i j =
          order I * difference X H i j + 2 * ((difference X H) * Hᵀ * (difference X H)) i j +
            ((X * (difference X H)ᵀ * X) i j - E i j) := by linarith
    have hround := rounding hn (hX i j) (hv i j) (he i j) hscore hsmall
    have hx0 : X i j ≠ 0 := by rcases hX i j with hh | hh <;> simp [hh]
    exact hp (hround.mpr (by simpa [difference, hne] using hx0))
  simp only [hr, hc] at hlow hbounds
  have hg := finalMask (P := P) hM ht hlow hbounds
  intro i j hi
  have hp := hg i j hi
  change (if P i j then -X i j else X i j) = H i j
  by_cases h : P i j
  · rw [if_pos h]
    have hn := hp.mp h
    rcases hX i j with h1 | h1 <;> rcases hH.2.1 i j with h2 | h2 <;>
      first | exact (hn (h1.trans h2.symm)).elim | norm_num [h1, h2]
  · rw [if_neg h]
    exact not_not.mp fun hh => h (hp.mpr hh)

end ListRepair
