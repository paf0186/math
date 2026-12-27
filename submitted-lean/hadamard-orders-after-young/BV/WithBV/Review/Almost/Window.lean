/- Source: claude-young-review, Review/Almost/Window.lean. -/
import Mathlib

/-!
# The kernel window (almost.tex Section 5)

If `t in [n, n+1)`, `j = n/X`, `Lq = t e^(s/Q)` with `Q = X/Y` and `s` within
`0.01` of a center `c` with `|j (-c) - 5.1| <= 0.051`, then
`5.02 Y < n - Lq < 5.18 Y`, so `v = (n - Lq)/2` lies in `(2.51 Y, 2.59 Y)`.
Every `j in [1, 2]` has such a center among `-5.1/(1 + (m + 1/2)/50)`, `m < 50`.
-/

open Real

namespace Review.Almost

theorem window (X Y n t s c P : ℝ) (hY : 1000 ≤ Y) (hXY : 100000 * Y ^ 2 ≤ X)
    (hn1 : X ≤ n) (hn2 : n ≤ 2 * X) (ht1 : n ≤ t) (ht2 : t < n + 1)
    (hc : |n / X * (-c) - 5.1| ≤ 0.051) (hs : |s - c| < 0.01)
    (hP : P = t * exp (s / (X / Y))) :
    5.02 * Y < n - P ∧ n - P < 5.18 * Y := by
  have Yp : 0 < Y := by linarith
  have Xp : 0 < X := by nlinarith
  have j1 : 1 ≤ n / X := by rw [le_div_iff₀ Xp]; linarith
  have j2 : n / X ≤ 2 := by rw [div_le_iff₀ Xp]; linarith
  -- |c| <= 5.1 and |s| <= 5.2
  have hc' := abs_le.mp hc
  have cneg : -c ≤ 5.2 := by
    have : n / X * (-c) ≤ 5.2 := by linarith
    nlinarith
  have cpos : 0 ≤ -c := by nlinarith
  have hs' := abs_lt.mp hs
  have sabs : |s| ≤ 5.3 := abs_le.mpr ⟨by linarith, by linarith⟩
  set Q := X / Y
  have Qp : 0 < Q := by positivity
  have Q10 : 100000 * Y ≤ Q := by
    simp only [Q]; rw [le_div_iff₀ Yp]; nlinarith
  set u := s / Q
  have uabs : |u| ≤ 1 := by
    simp only [u]; rw [abs_div, abs_of_pos Qp, div_le_one Qp]; linarith
  have r := abs_exp_sub_one_sub_id_le uabs
  have hr := abs_le.mp r
  have u2 : u ^ 2 ≤ 5.3 ^ 2 / Q ^ 2 := by
    simp only [u]; rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) sabs 2
  have hX : (10000 : ℝ) ≤ X := by nlinarith
  have tpos : 0 < t := by linarith
  -- the three pieces of n - P
  have key : n - P = (n - t) - Y * (t / X * s) - t * (exp u - 1 - u) := by
    rw [hP]
    have : t * u = Y * (t / X * s) := by simp only [u, Q]; field_simp
    linear_combination (-1 : ℝ) * this
  -- piece 2
  have e1 : |(t - n) / X * s| ≤ 0.001 := by
    rw [abs_mul, abs_div, abs_of_pos Xp]
    have h1 : |t - n| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |t - n| / X * |s| ≤ 1 / X * 5.3 := by
          apply mul_le_mul (div_le_div_of_nonneg_right h1 Xp.le) sabs (abs_nonneg _) (by positivity)
      _ ≤ 0.001 := by rw [div_mul_eq_mul_div, div_le_iff₀ Xp]; linarith
  have e2 : |n / X * (s - c)| ≤ 0.02 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc n / X * |s - c| ≤ 2 * 0.01 := mul_le_mul j2 hs.le (abs_nonneg _) (by norm_num)
      _ = 0.02 := by norm_num
  have p2 : 5.028 ≤ -(t / X * s) ∧ -(t / X * s) ≤ 5.172 := by
    have split : t / X * s = n / X * (-c) * (-1) + n / X * (s - c) + (t - n) / X * s := by ring
    have a := abs_le.mp e1
    have b := abs_le.mp e2
    constructor <;> linarith
  -- piece 3
  have p3 : |t * (exp u - 1 - u)| ≤ 0.001 * Y := by
    rw [abs_mul, abs_of_pos tpos]
    have tle : t ≤ 3 * X := by linarith
    have hQ2 : (5.3 : ℝ) ^ 2 / Q ^ 2 = 28.09 * Y ^ 2 / X ^ 2 := by simp only [Q]; field_simp; ring
    have b : t * |exp u - 1 - u| ≤ 3 * X * (28.09 * Y ^ 2 / X ^ 2) := by
      apply mul_le_mul tle (r.trans (u2.trans (le_of_eq hQ2))) (abs_nonneg _) (by positivity)
    have c : 3 * X * (28.09 * Y ^ 2 / X ^ 2) = 84.27 * (Y ^ 2 / X) := by field_simp; ring
    have d : Y ^ 2 / X ≤ 0.00001 := by rw [div_le_iff₀ Xp]; linarith
    rw [c] at b
    linarith
  have a3 := abs_le.mp p3
  have hn : -1 < n - t ∧ n - t ≤ 0 := ⟨by linarith, by linarith⟩
  have m1 := mul_le_mul_of_nonneg_left p2.1 Yp.le
  have m2 := mul_le_mul_of_nonneg_left p2.2 Yp.le
  rw [key]
  constructor <;> linarith

theorem kernel_center (j : ℝ) (h1 : 1 ≤ j) (h2 : j ≤ 2) : ∃ m : ℕ, m < 50 ∧
    |j * (5.1 / (1 + (m + 1 / 2) / 50)) - 5.1| ≤ 0.051 := by
  set m := min 49 ⌊(j - 1) * 50⌋₊
  refine ⟨m, by omega, ?_⟩
  have fl := Nat.floor_le (show 0 ≤ (j - 1) * 50 by linarith)
  have fl2 := Nat.lt_floor_add_one ((j - 1) * 50)
  have mle : (m : ℝ) ≤ ⌊(j - 1) * 50⌋₊ := by exact_mod_cast min_le_right _ _
  have m49 : (m : ℝ) ≤ 49 := by exact_mod_cast min_le_left _ _
  -- |j - jm| <= 0.01 with jm = 1 + (m + 1/2)/50
  have close : |j - (1 + (m + 1 / 2) / 50)| ≤ 0.01 := by
    rw [abs_le]; constructor
    · -- j >= 1 + m/50
      have : (m : ℝ) ≤ (j - 1) * 50 := le_trans mle fl
      linarith
    · rcases le_or_gt ⌊(j - 1) * 50⌋₊ 49 with h | h
      · have : m = ⌊(j - 1) * 50⌋₊ := by simp [m, h]
        have : (j - 1) * 50 < m + 1 := by rw [this]; exact fl2
        linarith
      · have : m = 49 := by simp [m]; omega
        rw [this]; push_cast; linarith
  have jm1 : (1 : ℝ) ≤ 1 + (m + 1 / 2) / 50 := by
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  have jmpos : (0 : ℝ) < 1 + (m + 1 / 2) / 50 := by linarith
  rw [show j * (5.1 / (1 + (m + 1 / 2) / 50)) - 5.1 =
      5.1 * ((j - (1 + (m + 1 / 2) / 50)) / (1 + (m + 1 / 2) / 50)) by field_simp]
  rw [abs_mul, abs_div, abs_of_pos jmpos, abs_of_pos (by norm_num : (0 : ℝ) < 5.1)]
  have : |j - (1 + (m + 1 / 2) / 50)| / (1 + (m + 1 / 2) / 50) ≤ 0.01 :=
    (div_le_self (abs_nonneg _) jm1).trans close
  linarith

end Review.Almost
