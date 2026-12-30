/- Source: claude-young-review, Review/Almost/ModelAsymp.lean. -/
import WithBV.Review.Almost.Asymptotics

/-!
# Growth conditions used for (model)
-/

open Real Filter

namespace Review.Almost

theorem ev_Y_ge (c : ℝ) : ∀ᶠ X : ℕ in atTop, c ≤ Y X := by
  have : Tendsto (fun X : ℕ => Y X) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_logX)
  exact this.eventually_ge_atTop c

theorem ev_logX_ge (c : ℝ) : ∀ᶠ X : ℕ in atTop, c ≤ log (X : ℝ) := tendsto_logX.eventually_ge_atTop c

theorem ev_cY_sq (c : ℝ) (hc : 0 < c) : ∀ᶠ X : ℕ in atTop, c * Y X ^ 2 ≤ X := by
  filter_upwards [tendsto_logX.eventually_ge_atTop ((10 : ℝ) ^ (10 : ℝ)),
    tendsto_logX.eventually_ge_atTop (2 * |log c|), eventually_gt_atTop 0] with X hl hl2 hX
  set l := log (X : ℝ)
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have split : l ^ (9 / 10 : ℝ) * l ^ (1 / 10 : ℝ) = l := by
    rw [← rpow_add l0]; norm_num
  have ten : (10 : ℝ) ≤ l ^ (1 / 10 : ℝ) := by
    have := rpow_le_rpow (by positivity) hl (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← rpow_mul (by norm_num), show (10 : ℝ) * (1 / 10) = 1 by norm_num, rpow_one] at this
  have p0 : 0 ≤ l ^ (9 / 10 : ℝ) := rpow_nonneg l0.le _
  have small : 2 * l ^ (9 / 10 : ℝ) ≤ l / 5 := by nlinarith
  have lc : log c ≤ |log c| := le_abs_self _
  have key : log (c * Y X ^ 2) ≤ log X := by
    rw [log_mul hc.ne' (by have := Y_pos X; positivity), log_pow, Y, log_exp]
    push_cast; linarith
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  exact (log_le_log_iff (by have := Y_pos X; positivity) hX').mp key

/-- `P (log log X + 1)^5 <= (log X)^(1/2)` for large `X`. -/
theorem ev_poly (P : ℝ) (hP : 0 ≤ P) : ∀ᶠ X : ℕ in atTop,
    P * (log (log (X : ℝ)) + 1) ^ 5 ≤ log (X : ℝ) ^ (1 / 2 : ℝ) := by
  filter_upwards [ev_loglog_ge (max 1 (1474560 * P))] with X hu
  set u := log (log (X : ℝ))
  have u1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have uP : 1474560 * P ≤ u := le_trans (le_max_right _ _) hu
  have l0 : 0 < log (X : ℝ) := by
    by_contra h
    push_neg at h
    have h0 : log (X : ℝ) = 0 := le_antisymm h (Real.log_natCast_nonneg X)
    have : u = 0 := by simp only [u]; rw [h0, log_zero]
    linarith
  have e : log (X : ℝ) ^ (1 / 2 : ℝ) = exp (u / 2) := by
    rw [rpow_def_of_pos l0, mul_one_div]
  rw [e]
  have ex := pow_div_factorial_le_exp (u / 2) (by linarith) 6
  have f6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [f6] at ex
  have a : (u + 1) ^ 5 ≤ 32 * u ^ 5 := by
    have : u + 1 ≤ 2 * u := by linarith
    calc (u + 1) ^ 5 ≤ (2 * u) ^ 5 := pow_le_pow_left₀ (by linarith) this 5
      _ = 32 * u ^ 5 := by ring
  have u5 : 0 ≤ u ^ 5 := by positivity
  have b : 1474560 * P * u ^ 5 ≤ u * u ^ 5 := mul_le_mul_of_nonneg_right uP u5
  calc P * (u + 1) ^ 5 ≤ P * (32 * u ^ 5) := mul_le_mul_of_nonneg_left a hP
    _ = (1474560 * P * u ^ 5) / 46080 := by ring
    _ ≤ (u * u ^ 5) / 46080 := by linarith
    _ = (u / 2) ^ 6 / 720 := by ring
    _ ≤ _ := ex

end Review.Almost
