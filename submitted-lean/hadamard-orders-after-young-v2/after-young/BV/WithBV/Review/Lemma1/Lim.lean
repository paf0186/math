/- Source: claude-young-review, Review/Lemma1/Lim.lean. -/
import Mathlib

/-!
# Limits used in the final estimates
-/

open Real Filter Topology Asymptotics

namespace Review.Lemma1

/-- `L^K exp(-b L^c) -> 0`. -/
theorem lim_pow_exp (K b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun L : ℝ => L ^ K * exp (-(b * L ^ c))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K / c) b hb
  have h2 : Tendsto (fun L : ℝ => L ^ c) atTop atTop := tendsto_rpow_atTop hc
  have := h1.comp h2
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [Function.comp]
  rw [← rpow_mul hL.le, mul_div_cancel₀ K hc.ne', neg_mul]

/-- `(log L)^K L^(-d) -> 0`. -/
theorem lim_log_pow (K : ℕ) (d : ℝ) (hd : 0 < d) :
    Tendsto (fun L : ℝ => Real.log L ^ K * L ^ (-d)) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp only [pow_zero, one_mul]
    exact tendsto_rpow_neg_atTop hd
  · have ho : Real.log =o[atTop] fun x : ℝ => x ^ (d / K) :=
      isLittleO_log_rpow_atTop (by positivity)
    have hoK := ho.pow (n := K) hK
    have e : (fun x : ℝ => (x ^ (d / K)) ^ K) =ᶠ[atTop] fun x => x ^ d := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← rpow_natCast, ← rpow_mul hx.le, div_mul_cancel₀ d (by positivity)]
    have hoK' := hoK.trans_eventuallyEq e
    have := hoK'.tendsto_div_nhds_zero
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    show Real.log x ^ K / x ^ d = Real.log x ^ K * x ^ (-d)
    rw [rpow_neg hx.le, div_eq_mul_inv]

end Review.Lemma1
