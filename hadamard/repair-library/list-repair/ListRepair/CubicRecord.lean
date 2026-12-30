import ListRepair.Coverage
import ListRepair.FiniteRecords

open Matrix
open scoped BigOperators

namespace ListRepair

noncomputable section

open Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Edits (X H : Matrix I I ℚ) := {p : I × I // X p.1 p.2 ≠ H p.1 p.2}

abbrev RowEdits (X H : Matrix I I ℚ) (i : I) := {j : I // X i j ≠ H i j}

def editCount (X H : Matrix I I ℚ) : ℕ := Fintype.card (Edits X H)

def rowEditCount (X H : Matrix I I ℚ) (i : I) : ℕ := Fintype.card (RowEdits X H i)

theorem editCount_eq_size (X H : Matrix I I ℚ) :
    (editCount X H : ℚ) = size (fun i j => X i j ≠ H i j) := by
  simp [editCount, Fintype.card_subtype, Finset.card_filter, size, rowCount, indicator,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : X i j = H i j <;> simp [h]

theorem rowEditCount_eq (X H : Matrix I I ℚ) (i : I) :
    (rowEditCount X H i : ℚ) = rowCount (fun i j => X i j ≠ H i j) i := by
  simp [rowEditCount, Fintype.card_subtype, Finset.card_filter, rowCount, indicator]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : X i j = H i j <;> simp [h]

theorem rowEditCount_le (X H : Matrix I I ℚ) (i : I) :
    rowEditCount X H i ≤ Fintype.card I :=
  Fintype.card_le_of_injective (fun j : RowEdits X H i => j.val) Subtype.val_injective

theorem editCount_le (X H : Matrix I I ℚ) : editCount X H ≤ Fintype.card I ^ 2 := by
  simpa only [editCount, Fintype.card_prod, pow_two] using
    Fintype.card_le_of_injective (fun p : Edits X H => p.val) Subtype.val_injective

theorem editCount_eq_zero_iff (X H : Matrix I I ℚ) : editCount X H = 0 ↔ X = H := by
  constructor
  · intro h
    ext i j
    by_contra hij
    have : Nonempty (Edits X H) := ⟨⟨(i,j), hij⟩⟩
    exact (Nat.ne_of_gt Fintype.card_pos) h
  · rintro rfl
    simp [editCount, Fintype.card_subtype]

theorem rowLoad_count {X H : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X) (i : I) :
    rowLoad (difference X H) i = rowEditCount X H i := by
  simp only [rowEditCount_eq, rowLoad, rowCount, difference_abs hX]

theorem colLoad_count {X H : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X) (j : I) :
    colLoad (difference X H) j = columnCount (fun i j => X i j ≠ H i j) j := by
  simp only [colLoad, columnCount, difference_abs hX]

theorem sign_abs {X : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X) (i j : I) :
    |X i j| = 1 := by rcases hX i j with h | h <;> simp [h]

/-- The record stores coordinates with replacement and an integer edit count. -/
def cubicEstimate (X : Matrix I I ℚ) (t : ℕ) {m : ℕ} (sample : Fin m → I × I) :
    Matrix I I ℚ :=
  fun i j => (t : ℚ) * ((∑ k, X i (sample k).2 * X (sample k).1 (sample k).2 *
    X (sample k).1 j) / m)

theorem editMean (X H : Matrix I I ℚ) (i j : I) :
    (X * (difference X H)ᵀ * X) i j =
      ∑ p : Edits X H, X i p.val.2 * X p.val.1 p.val.2 * X p.val.1 j := by
  rw [estimateSum]
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : I × I => X p.1 p.2 ≠ H p.1 p.2)
    (fun p => by simp) (fun p => X i p.2 * X p.1 p.2 * X p.1 j)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : X p.1 p.2 = H p.1 p.2 <;> simp [h]

/-- Specialization of simultaneous finite sampling to the cubic correction. -/
theorem exists_cubic_record {X H : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X)
    {C : ℚ} (hC : 1 ≤ C) (ht : 0 < editCount X H)
    (htC : (editCount X H : ℚ) ≤ C * order I)
    {m : ℕ} (hm : 0 < m)
    (hsize : (2 * (Fintype.card I : ℝ) ^ 2) *
      Real.exp (-(m : ℝ) * (1 / (16 * (C : ℝ))) ^ 2 / 4) < 1) :
    ∃ sample : Fin m → Edits X H, ∀ i j,
      |(X * (difference X H)ᵀ * X) i j -
        cubicEstimate X (editCount X H) (fun k => (sample k).val) i j| ≤ order I / 8 := by
  let A := Edits X H
  let μ (_ : A) : ℝ := 1 / editCount X H
  let f (ij : I × I) (p : A) : ℝ :=
    (X ij.1 p.val.2 * X p.val.1 p.val.2 * X p.val.1 ij.2 : ℚ)
  have htr : (0 : ℝ) < editCount X H := by exact_mod_cast ht
  have hCr : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hμ : ∑ p, μ p = 1 := by
    simp only [μ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (editCount X H : ℝ) * (1 / editCount X H) = 1
    field_simp
  have hf (ij : I × I) (p : A) : |f ij p| ≤ 1 := by
    change |((X ij.1 p.val.2 * X p.val.1 p.val.2 * X p.val.1 ij.2 : ℚ) : ℝ)| ≤ 1
    rw [← Rat.cast_abs, abs_mul, abs_mul, sign_abs hX, sign_abs hX, sign_abs hX]
    norm_num
  have hδ : 0 < 1 / (16 * (C : ℝ)) := by positivity
  have hδ' : 1 / (16 * (C : ℝ)) ≤ 1 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  obtain ⟨items, hl, h⟩ := exists_sample_twoSided μ (fun _ => by positivity) hμ f hf hδ hδ'
    m (by simpa [Fintype.card_prod, pow_two] using hsize)
  subst m
  refine ⟨items.get, fun i j => ?_⟩
  have hj := h (i,j)
  rw [← sum_list_get] at hj
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hj
  have hmean : (∑ p, μ p * f (i,j) p) =
      (((X * (difference X H)ᵀ * X) i j : ℚ) : ℝ) / editCount X H := by
    rw [editMean]
    push_cast
    simp only [μ, ← Finset.mul_sum, div_eq_mul_inv, one_mul]
    rw [mul_comm]
    rfl
  rw [hmean, ← mul_div_assoc] at hj
  have hmr : (0 : ℝ) < items.length := by exact_mod_cast hm
  have htCr : (editCount X H : ℝ) ≤ (C : ℝ) * Fintype.card I := by exact_mod_cast htC
  have hq : (8 : ℝ) * (C : ℝ) ≠ 0 := by positivity
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  change |(((X * (difference X H)ᵀ * X) i j : ℚ) : ℝ) -
    (cubicEstimate X (editCount X H) (fun k => (items.get k).val) i j : ℝ)| ≤ _
  rw [show (cubicEstimate X (editCount X H) (fun k => (items.get k).val) i j : ℝ) =
      (editCount X H : ℝ) * ((∑ k, f (i,j) (items.get k)) / items.length) by
    simp [cubicEstimate, f]]
  rw [show (((X * (difference X H)ᵀ * X) i j : ℚ) : ℝ) -
      (editCount X H : ℝ) * ((∑ k, f (i,j) (items.get k)) / items.length) =
      -((editCount X H : ℝ) / items.length) *
        ((∑ k, f (i,j) (items.get k)) -
          (items.length : ℝ) * (((X * (difference X H)ᵀ * X) i j : ℚ) : ℝ) /
          editCount X H) by field_simp; ring]
  rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hj.le (by positivity :
    0 ≤ (editCount X H : ℝ) / items.length)
  have heq : ((editCount X H : ℝ) / items.length) *
      ((items.length : ℝ) * (2 * (1 / (16 * (C : ℝ))))) =
      (editCount X H : ℝ) / (8 * (C : ℝ)) := by field_simp; ring
  rw [heq] at hh
  exact hh.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith only [htCr]))

end

end ListRepair
