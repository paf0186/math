/- Source: claude-short-khale, WithBV/ShortKhale/MeanAsymp.lean. -/
import WithBV.ShortKhale.Asymp

/-!
# Eventual inequalities in `u = log X` for the final bound of (short)
-/

open Real Filter

namespace ShortKhale

/-- `c u^e (1 + log u) ≤ u^0.28 / 8` for `e < 0.28` and large `u`. -/
lemma ev_small_pow (c e : ℝ) (he : e < 0.28) :
    ∀ᶠ u : ℝ in atTop, c * u ^ e * (1 + Real.log u) ≤ u ^ (0.28 : ℝ) / 8 := by
  set δ := 0.28 - e
  have hδ : 0 < δ := by simp only [δ]; linarith
  set ε := 1 / (16 * (|c| + 1))
  have hε : 0 < ε := by positivity
  filter_upwards [ev_log_le δ ε hδ hε, eventually_ge_atTop (Real.exp 1)] with u h1 hu
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog1 : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  have hue : 0 ≤ u ^ e := Real.rpow_nonneg hu0.le e
  have h2 : 1 + Real.log u ≤ 2 * ε * u ^ δ := by linarith
  have hsplit : u ^ e * u ^ δ = u ^ (0.28 : ℝ) := by
    rw [← Real.rpow_add hu0]; congr 1; simp only [δ]; ring
  calc c * u ^ e * (1 + Real.log u) ≤ |c| * u ^ e * (1 + Real.log u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self c) hue) (by linarith)
    _ ≤ |c| * u ^ e * (2 * ε * u ^ δ) := by gcongr
    _ = 2 * ε * |c| * u ^ (0.28 : ℝ) := by rw [← hsplit]; ring
    _ ≤ u ^ (0.28 : ℝ) / 8 := by
        have : 2 * ε * |c| ≤ 1 / 8 := by
          have e : 2 * ε * |c| = |c| / (8 * (|c| + 1)) := by simp only [ε]; field_simp; ring
          rw [e, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg c]
        have := Real.rpow_nonneg hu0.le (0.28 : ℝ)
        nlinarith

/-- The exponent inequality for the large-`P` part. -/
lemma ev_P2_exp (A C : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∀ k : ℕ, (k : ℝ) ≤ 3 * u ^ (0.1 : ℝ) →
      C + (4 + 2 * k * (A + 5) + 4 * k + A) * Real.log u + k / 70 +
        (k : ℝ) ^ 2 * (3 + Real.log u) ≤ 2 * u ^ (0.28 : ℝ) := by
  filter_upwards [ev_small_pow |C| 0 (by norm_num), ev_small_pow |4 + A| 0 (by norm_num),
    ev_small_pow (3 * (2 * |A| + 14)) 0.1 (by norm_num), ev_small_pow (3 / 70) 0.1 (by norm_num),
    ev_small_pow 27 0.2 (by norm_num), eventually_ge_atTop (Real.exp 1)]
    with u h1 h2 h3 h4 h5 hu k hk
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog1 : 1 ≤ Real.log u := by rwa [Real.le_log_iff_exp_le hu0]
  simp only [Real.rpow_zero, mul_one] at h1 h2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp1 : 0 ≤ u ^ (0.1 : ℝ) := Real.rpow_nonneg hu0.le _
  have hsq : u ^ (0.1 : ℝ) * u ^ (0.1 : ℝ) = u ^ (0.2 : ℝ) := by
    rw [← Real.rpow_add hu0]; norm_num
  have hk2 : (k : ℝ) ^ 2 ≤ 9 * u ^ (0.2 : ℝ) := by
    rw [← hsq]; nlinarith
  -- the term `2 k (A+5) log u + 4 k log u = k (2A + 14) log u`
  have t3 : (2 * k * (A + 5) + 4 * k) * Real.log u ≤
      3 * (2 * |A| + 14) * u ^ (0.1 : ℝ) * (1 + Real.log u) := by
    have : 2 * (k : ℝ) * (A + 5) + 4 * k ≤ k * (2 * |A| + 14) := by
      nlinarith [le_abs_self A]
    calc (2 * k * (A + 5) + 4 * k) * Real.log u ≤ k * (2 * |A| + 14) * Real.log u :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ ≤ (3 * u ^ (0.1 : ℝ)) * (2 * |A| + 14) * (1 + Real.log u) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) (by linarith)
            (by linarith) (by positivity)
      _ = _ := by ring
  have t4 : (k : ℝ) / 70 ≤ 3 / 70 * u ^ (0.1 : ℝ) * (1 + Real.log u) := by
    have : (k : ℝ) / 70 ≤ 3 / 70 * u ^ (0.1 : ℝ) := by linarith
    nlinarith
  have t5 : (k : ℝ) ^ 2 * (3 + Real.log u) ≤ 27 * u ^ (0.2 : ℝ) * (1 + Real.log u) := by
    have : 3 + Real.log u ≤ 3 * (1 + Real.log u) := by linarith
    calc (k : ℝ) ^ 2 * (3 + Real.log u) ≤ 9 * u ^ (0.2 : ℝ) * (3 * (1 + Real.log u)) :=
          mul_le_mul hk2 this (by linarith) (by positivity)
      _ = _ := by ring
  have t2 : (4 + A) * Real.log u ≤ |4 + A| * (1 + Real.log u) := by
    have := le_abs_self (4 + A)
    nlinarith [abs_nonneg (4 + A)]
  have t1 : C ≤ |C| * (1 + Real.log u) := by
    have := le_abs_self C
    nlinarith [abs_nonneg C]
  have hp28 : 0 ≤ u ^ (0.28 : ℝ) := Real.rpow_nonneg hu0.le _
  have e : C + (4 + 2 * k * (A + 5) + 4 * k + A) * Real.log u + k / 70 +
      (k : ℝ) ^ 2 * (3 + Real.log u) = C + (4 + A) * Real.log u +
        (2 * k * (A + 5) + 4 * k) * Real.log u + k / 70 + (k : ℝ) ^ 2 * (3 + Real.log u) := by
    ring
  rw [e]
  linarith

end ShortKhale
