/- Source: claude-review-four, Young/FD/Ev.lean. -/
import WithBV.FD.Weights

/-!
# Size conditions for large `X`

With `u = log X`, `Y = exp(u^(9/10))`: polynomial factors in `u` are beaten by
`exp(c u^theta)`, and Teravainen's interval conditions hold.
-/

open Finset Real Filter

namespace Young.FD
open Young.Review

theorem ev_pow_le_exp (k : ℕ) (c θ : ℝ) (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ u : ℝ in atTop, u ^ k ≤ exp (c * u ^ θ) := by
  have lo := (isLittleO_log_rpow_atTop hθ).bound (c := c / (k + 1)) (by positivity)
  filter_upwards [lo, eventually_gt_atTop 1] with u hu u1
  have u0 : 0 < u := by linarith
  rw [Real.norm_of_nonneg (log_nonneg u1.le), Real.norm_of_nonneg (rpow_nonneg u0.le _)] at hu
  rw [← exp_log (pow_pos u0 k), log_pow]
  apply exp_le_exp.mpr
  have : (k:ℝ) * log u ≤ (k + 1) * log u := by nlinarith [log_nonneg u1.le]
  have h2 : ((k:ℝ) + 1) * log u ≤ ((k:ℝ) + 1) * (c / (k + 1) * u ^ θ) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have h3 : ((k:ℝ) + 1) * (c / (k + 1) * u ^ θ) = c * u ^ θ := by field_simp
  linarith

/-- Pull an eventual statement in `u` back to `X` through `u = log X`. -/
theorem ev_log {p : ℝ → Prop} (h : ∀ᶠ u : ℝ in atTop, p u) : ∀ᶠ X : ℝ in atTop, p (log X) :=
  tendsto_log_atTop.eventually h

theorem logY_eq (X : ℝ) : log (Yof X) = log X ^ (9/10:ℝ) := by
  unfold Yof; rw [log_exp]

theorem log3Y_ge (X : ℝ) : log X ^ (9/10:ℝ) ≤ log (3 * Yof X) := by
  rw [log_mul (by norm_num) (Yof_pos X).ne', logY_eq]
  have : (0:ℝ) ≤ log 3 := log_nonneg (by norm_num)
  linarith

/-- `(log 3Y)^theta >= u^(9 theta / 10)`. -/
theorem log3Y_pow_ge {X θ : ℝ} (hX : 1 ≤ log X) (hθ : 0 ≤ θ) :
    log X ^ (9/10 * θ) ≤ log (3 * Yof X) ^ θ := by
  rw [rpow_mul (by linarith)]
  exact rpow_le_rpow (by positivity) (log3Y_ge X) hθ

theorem ev_Y_ge (M : ℝ) : ∀ᶠ X : ℝ in atTop, M ≤ Yof X :=
  tendsto_Yof.eventually (eventually_ge_atTop M)

/-- `u^k <= exp(c u^(9/10))`, i.e. `u^k <= Y^c`, eventually. -/
theorem ev_pow_le_Ypow (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, log X ^ k ≤ exp (c * log X ^ (9/10:ℝ)) :=
  ev_log (ev_pow_le_exp k c (9/10) hc (by norm_num))

/-- `log (11 Y) <= u`. -/
theorem ev_log11Y : ∀ᶠ X : ℝ in atTop, log (11 * Yof X) ≤ log X := by
  have t : Tendsto (fun u : ℝ => u ^ (1/10:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ev_log (t.eventually (eventually_ge_atTop 2)), ev_log (eventually_ge_atTop 20)]
    with X h1 h2
  rw [log_mul (by norm_num) (Yof_pos X).ne', logY_eq]
  have u0 : 0 < log X := by linarith
  have e : log X ^ (9/10:ℝ) * log X ^ (1/10:ℝ) = log X := by
    rw [← rpow_add u0]; norm_num
  have : log X ^ (9/10:ℝ) ≤ log X / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h1 (rpow_nonneg u0.le (9/10:ℝ))
    linarith
  have l11 : log (11:ℝ) ≤ 10 := by
    have := log_le_sub_one_of_pos (x := (11:ℝ)) (by norm_num); linarith
  linarith

/-- `e (1 + log(u^a))^3 <= u` for a fixed natural `a`. -/
theorem ev_euler_le (a : ℕ) (ha : 1 ≤ a) :
    ∀ᶠ X : ℝ in atTop, exp 1 * (1 + log (log X ^ a)) ^ 3 ≤ log X := by
  have lo := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ) < 1)).bound
    (c := 1 / (exp 1 * (2 * a) ^ 3)) (by positivity)
  filter_upwards [ev_log lo, ev_log (eventually_ge_atTop (exp 1))] with X hX h1
  set u := log X
  have u0 : 0 < u := lt_of_lt_of_le (exp_pos 1) h1
  have lu1 : 1 ≤ log u := by simpa using log_le_log (exp_pos 1) h1
  rw [Real.norm_of_nonneg (rpow_nonneg (by linarith) _), Real.norm_of_nonneg (rpow_nonneg u0.le _),
    rpow_one, show log u ^ (3:ℝ) = log u ^ 3 by norm_cast] at hX
  rw [log_pow]
  have ar : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : 1 + (a:ℝ) * log u ≤ 2 * a * log u := by nlinarith
  have h3 : (1 + (a:ℝ) * log u) ^ 3 ≤ (2 * a) ^ 3 * log u ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 3
  have e0 : 0 < exp (1:ℝ) * (2 * a) ^ 3 := by positivity
  calc exp 1 * (1 + (a:ℝ) * log u) ^ 3 ≤ exp 1 * ((2 * a) ^ 3 * log u ^ 3) :=
        mul_le_mul_of_nonneg_left h3 (exp_pos 1).le
    _ = (exp 1 * (2 * a) ^ 3) * log u ^ 3 := by ring
    _ ≤ (exp 1 * (2 * a) ^ 3) * (1 / (exp 1 * (2 * a) ^ 3) * u) :=
        mul_le_mul_of_nonneg_left hX e0.le
    _ = u := by field_simp

end Young.FD
