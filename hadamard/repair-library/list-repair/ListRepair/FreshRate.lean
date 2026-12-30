import ListRepair.FreshLower
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The Walsh success bound vanishes below a constant times the square of
the logarithm of the order. -/

open Filter
open scoped Topology

namespace ListRepair.Fresh

noncomputable section

def walshNoiseCutoff (ρ₀ : ℝ) : ℝ := (1 - ρ₀ ^ 2) / (64 * Real.log 2)

private theorem one_sub_sq_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) : 0 < 1 - ρ ^ 2 := by
  rw [show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring]
  exact mul_pos (by linarith) (by linarith)

theorem walshNoiseCutoff_pos {ρ₀ : ℝ} (h₀ : 0 ≤ ρ₀) (h₁ : ρ₀ < 1) :
    0 < walshNoiseCutoff ρ₀ :=
  div_pos (one_sub_sq_pos h₀ h₁) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

private theorem walsh_exponent_ge {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 / 8 ≤ ((k / 2 * (k - k / 2) : ℕ) : ℝ) := by
  have ha : k ≤ 4 * (k / 2) := by omega
  have hb : k ≤ 2 * (k - k / 2) := by omega
  have ha' : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast ha
  have hb' : (k : ℝ) ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by exact_mod_cast hb
  calc
    _ = ((k : ℝ) / 4) * ((k : ℝ) / 2) := by ring
    _ ≤ ((k / 2 : ℕ) : ℝ) * ((k - k / 2 : ℕ) : ℝ) := by
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by push_cast; rfl

private theorem walsh_success_bound_le_exp {k : ℕ} (hk : 2 ≤ k)
    {p ρ ρ₀ : ℝ} (hp : 0 ≤ p) (hρ : 0 ≤ ρ) (hle : ρ ≤ ρ₀) (h₁ : ρ₀ < 1)
    (hbudget : (2 : ℝ) ^ k * p * ρ ^ 2 ≤ walshNoiseCutoff ρ₀ * Real.log ((2 : ℝ) ^ k) ^ 2) :
    walshSuccessBound k p ρ ≤ Real.exp (-(k : ℝ) * Real.log 2 / 32) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < 1 - ρ₀ ^ 2 := one_sub_sq_pos (hρ.trans hle) h₁
  have hden_le : 1 - ρ₀ ^ 2 ≤ 1 - ρ ^ 2 :=
    sub_le_sub_left (pow_le_pow_left₀ hρ hle 2) 1
  let r := 4 * p * ρ ^ 2 / (1 - ρ ^ 2)
  have hr : 0 ≤ r := div_nonneg (by positivity) (hden.le.trans hden_le)
  have hN : (2 : ℝ) ^ (k / 2 * (k - k / 2)) =
      Real.exp (((k / 2 * (k - k / 2) : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have hpow : noiseFactor p ρ ^ (2 ^ k : ℕ) ≤ Real.exp ((2 : ℝ) ^ k * r) := by
    have h : noiseFactor p ρ ≤ Real.exp r := by
      change 1 + r ≤ Real.exp r
      simpa only [add_comm] using Real.add_one_le_exp r
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by change 0 ≤ 1 + r; positivity) h _
  have hsize : (2 : ℝ) ^ k * r ≤ (k : ℝ) ^ 2 * Real.log 2 / 16 := by
    calc
      _ ≤ (2 : ℝ) ^ k * (4 * p * ρ ^ 2 / (1 - ρ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hden hden_le) (by positivity)
      _ = (4 / (1 - ρ₀ ^ 2)) * ((2 : ℝ) ^ k * p * ρ ^ 2) := by ring
      _ ≤ (4 / (1 - ρ₀ ^ 2)) * (walshNoiseCutoff ρ₀ * Real.log ((2 : ℝ) ^ k) ^ 2) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by
        rw [walshNoiseCutoff, Real.log_pow]
        field_simp [hden.ne', hlog.ne']
        ring
  have hdecay : (k : ℝ) * Real.log 2 ≤ (k : ℝ) ^ 2 * Real.log 2 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by positivity) (show (0 : ℝ) ≤ k - 1 by linarith)]
    exact mul_le_mul_of_nonneg_right hkk hlog.le
  apply Real.sqrt_le_iff.mpr
  refine ⟨Real.exp_nonneg _, ?_⟩
  calc
    _ ≤ Real.exp ((2 : ℝ) ^ k * r) / (2 : ℝ) ^ (k / 2 * (k - k / 2)) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ ≤ _ := by
      rw [hN, ← Real.exp_sub, ← Real.exp_ofNat_mul, Real.exp_le_exp]
      have hab := mul_le_mul_of_nonneg_right (walsh_exponent_ge hk) hlog.le
      linarith only [hab, hdecay, hsize]

theorem walsh_success_bound_tendsto_zero {ρ₀ : ℝ} (h₁ : ρ₀ < 1) {p ρ : ℕ → ℝ}
    (h : ∀ᶠ k in atTop, 0 ≤ p k ∧ 0 ≤ ρ k ∧ ρ k ≤ ρ₀ ∧
      (2 : ℝ) ^ k * p k * ρ k ^ 2 ≤ walshNoiseCutoff ρ₀ * Real.log ((2 : ℝ) ^ k) ^ 2) :
    Tendsto (fun k => walshSuccessBound k (p k) (ρ k)) atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbot : Tendsto (fun k : ℕ => -(Real.log 2 / 32) * (k : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ) * Real.log 2 / 32)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_atBot.comp hbot using 1
    ext k
    change Real.exp (-(k : ℝ) * Real.log 2 / 32) = Real.exp (-(Real.log 2 / 32) * k)
    congr 1
    ring
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with k hk hk'
  exact walsh_success_bound_le_exp hk' hk.1 hk.2.1 hk.2.2.1 h₁ hk.2.2.2

end

end ListRepair.Fresh
