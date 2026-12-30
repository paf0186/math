/- Source: claude-young-review, Review/Almost/Holder.lean. -/
import Mathlib

/-! Weighted Holder with exponents `4/3` and `4`, as in almost.tex Section 3. -/

open Finset Real

namespace Review.Almost

theorem holder43 {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, w i * f i * g i ≤
      (∑ i ∈ s, w i * f i ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) * (∑ i ∈ s, w i * g i ^ 4) ^ (1 / 4 : ℝ) := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    constructor <;> norm_num
  have h := inner_le_Lp_mul_Lq_of_nonneg s hpq
    (f := fun i => w i ^ (3 / 4 : ℝ) * f i) (g := fun i => w i ^ (1 / 4 : ℝ) * g i)
    (fun i hi => mul_nonneg (rpow_nonneg (hw i hi) _) (hf i hi))
    (fun i hi => mul_nonneg (rpow_nonneg (hw i hi) _) (hg i hi))
  have e1 : ∀ i ∈ s, (w i ^ (3 / 4 : ℝ) * f i) * (w i ^ (1 / 4 : ℝ) * g i) = w i * f i * g i := by
    intro i hi
    have : w i ^ (3 / 4 : ℝ) * w i ^ (1 / 4 : ℝ) = w i := by
      rw [← rpow_add' (hw i hi) (by norm_num)]; norm_num
    calc _ = (w i ^ (3 / 4 : ℝ) * w i ^ (1 / 4 : ℝ)) * f i * g i := by ring
      _ = _ := by rw [this]
  have e2 : ∀ i ∈ s, (w i ^ (3 / 4 : ℝ) * f i) ^ (4 / 3 : ℝ) = w i * f i ^ (4 / 3 : ℝ) := by
    intro i hi
    rw [mul_rpow (rpow_nonneg (hw i hi) _) (hf i hi), ← rpow_mul (hw i hi)]; norm_num
  have e3 : ∀ i ∈ s, (w i ^ (1 / 4 : ℝ) * g i) ^ (4 : ℝ) = w i * g i ^ 4 := by
    intro i hi
    rw [mul_rpow (rpow_nonneg (hw i hi) _) (hg i hi), ← rpow_mul (hw i hi)]
    norm_num
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h
  simpa [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] using h

end Review.Almost
