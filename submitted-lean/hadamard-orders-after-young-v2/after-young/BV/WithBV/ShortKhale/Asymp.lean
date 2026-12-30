/- Source: claude-short-khale, WithBV/ShortKhale/Asymp.lean. -/
import Mathlib

/-!
# Eventual inequalities in `u = log X` used by the zero-free strip
-/

open Real Filter Asymptotics

namespace ShortKhale

lemma ev_log_le (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ c * u ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound hc
  filter_upwards [h, eventually_ge_atTop 1] with u hu hu1
  have h1 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have h2 : 0 ≤ u ^ r := rpow_nonneg (by linarith) r
  rwa [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hu

/-- The Vinogradov-Korobov denominator at height `exp(4u)`, modulus `u^2`,
is at most `u^(7/10)/2` for large `u`. -/
lemma ev_vk :
    ∀ᶠ u : ℝ in atTop,
      10.5 * (2 * Real.log u) + 61.5 * (4 * u) ^ (2 / 3 : ℝ) * Real.log (4 * u) ^ (1 / 3 : ℝ) ≤
        u ^ (7 / 10 : ℝ) / 2 := by
  filter_upwards [ev_log_le (7 / 10) (1 / 100) (by norm_num) (by norm_num),
    ev_log_le (1 / 10) (1 / 2000000000) (by norm_num) (by norm_num),
    eventually_ge_atTop (4 : ℝ)] with u h1 h2 hu4
  have hu0 : 0 < u := by linarith
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog4 : Real.log 4 ≤ Real.log u := Real.log_le_log (by norm_num) hu4
  -- log (4u) ≤ 2 log u ≤ 1e-9 u^(1/10)
  have hl4u : Real.log (4 * u) ≤ (1 / 1000000000) * u ^ (1 / 10 : ℝ) := by
    rw [Real.log_mul (by norm_num) hu0.ne']
    linarith
  have hl4u0 : 0 ≤ Real.log (4 * u) := Real.log_nonneg (by linarith)
  have hcube : Real.log (4 * u) ^ (1 / 3 : ℝ) ≤ (1 / 1000) * u ^ (1 / 30 : ℝ) := by
    calc Real.log (4 * u) ^ (1 / 3 : ℝ)
        ≤ ((1 / 1000000000) * u ^ (1 / 10 : ℝ)) ^ (1 / 3 : ℝ) :=
          rpow_le_rpow hl4u0 hl4u (by norm_num)
      _ = (1 / 1000) * u ^ (1 / 30 : ℝ) := by
          rw [mul_rpow (by norm_num) (rpow_nonneg hu0.le _), ← rpow_mul hu0.le]
          congr 1
          · rw [show (1 / 1000000000 : ℝ) = (1 / 1000) ^ (3 : ℝ) by norm_num,
              ← rpow_mul (by norm_num)]
            norm_num
          · norm_num
  have h4 : (4 * u) ^ (2 / 3 : ℝ) ≤ 4 * u ^ (2 / 3 : ℝ) := by
    rw [mul_rpow (by norm_num) hu0.le]
    gcongr
    calc (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := rpow_one 4
  have hsplit : u ^ (2 / 3 : ℝ) * u ^ (1 / 30 : ℝ) = u ^ (7 / 10 : ℝ) := by
    rw [← rpow_add hu0]; norm_num
  have hA : 0 ≤ (4 * u) ^ (2 / 3 : ℝ) := rpow_nonneg (by linarith) _
  have hB : 0 ≤ Real.log (4 * u) ^ (1 / 3 : ℝ) := rpow_nonneg hl4u0 _
  have hC : 0 ≤ u ^ (2 / 3 : ℝ) := rpow_nonneg hu0.le _
  have hmain : (4 * u) ^ (2 / 3 : ℝ) * Real.log (4 * u) ^ (1 / 3 : ℝ) ≤
      (4 / 1000) * u ^ (7 / 10 : ℝ) := by
    calc (4 * u) ^ (2 / 3 : ℝ) * Real.log (4 * u) ^ (1 / 3 : ℝ)
        ≤ (4 * u ^ (2 / 3 : ℝ)) * ((1 / 1000) * u ^ (1 / 30 : ℝ)) :=
          mul_le_mul h4 hcube hB (by positivity)
      _ = (4 / 1000) * (u ^ (2 / 3 : ℝ) * u ^ (1 / 30 : ℝ)) := by ring
      _ = (4 / 1000) * u ^ (7 / 10 : ℝ) := by rw [hsplit]
  nlinarith [hmain]

/-- `2 u^(-7/10) (2 log u + 3) < c` for large `u`. -/
lemma ev_classical (c : ℝ) (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, 2 * u ^ (-(7 / 10 : ℝ)) * (2 * Real.log u + 3) < c := by
  filter_upwards [ev_log_le (7 / 10) (c / 8) (by norm_num) (by positivity),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 10)).eventually_gt_atTop (12 / c),
    eventually_gt_atTop (0 : ℝ)] with u h1 h2 hu0
  have hp : 0 < u ^ (7 / 10 : ℝ) := rpow_pos_of_pos hu0 _
  have he : 2 * u ^ (-(7 / 10 : ℝ)) * (2 * Real.log u + 3) =
      (4 * Real.log u + 6) / u ^ (7 / 10 : ℝ) := by
    rw [rpow_neg hu0.le]; field_simp; ring
  rw [he, div_lt_iff₀ hp]
  have : 12 < c * u ^ (7 / 10 : ℝ) := by rwa [div_lt_iff₀ hc, mul_comm] at h2
  nlinarith

/-- `2 u^(-7/10) < c u^(-1/2)` for large `u`. -/
lemma ev_siegel (c : ℝ) (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, 2 * u ^ (-(7 / 10 : ℝ)) < c * u ^ (-(1 / 2 : ℝ)) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_gt_atTop (2 / c),
    eventually_gt_atTop (0 : ℝ)] with u h2 hu0
  have hsplit : u ^ (-(1 / 2 : ℝ)) = u ^ (1 / 5 : ℝ) * u ^ (-(7 / 10 : ℝ)) := by
    rw [← rpow_add hu0]; norm_num
  have hp : 0 < u ^ (-(7 / 10 : ℝ)) := rpow_pos_of_pos hu0 _
  have : 2 < c * u ^ (1 / 5 : ℝ) := by rwa [div_lt_iff₀ hc, mul_comm] at h2
  rw [hsplit]
  nlinarith

/-- `2 u^(-7/10) ≤ δ` for large `u`. -/
lemma ev_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, 2 * u ^ (-(7 / 10 : ℝ)) ≤ δ := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 10)).eventually
    (ge_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))
  filter_upwards [h] with u hu
  linarith

end ShortKhale
