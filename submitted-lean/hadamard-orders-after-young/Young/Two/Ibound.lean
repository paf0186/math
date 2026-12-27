/- Source: claude-six-products and codex-young-two, Young/Two/Ibound.lean. -/
import Young.Filler.Main
import Young.Filler.Assembly

/-!
# two.tex Section 3: `|I(u)| ≤ min(1, 3/(2|u|))` and `∫ |I|^2 ≤ 6`
-/

open Real Finset MeasureTheory

namespace Young.Filler

/-- One term of `I`: `|T| ≤ 1` and `|T| |u| ≤ 3/2`. -/
theorem norm_term_le2 (u w : ℝ) (hw : 0.98 ≤ w) :
    ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y)‖ ≤ 1 ∧
      ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y)‖ * |u| ≤ 3 / 2 := by
  set T := ∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y)
  have inner : ∀ x ∈ Set.uIoc (1/2 : ℝ) 1,
      ‖∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y)‖ ≤ 2 ∧
      ‖∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y)‖ * |u| ≤ 3 := by
    intro x hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [intervalIntegral.integral_const_mul, norm_mul]
    simp only [Complex.norm_ofNat]
    have b1 := norm_integral_e_le (u * w * x)
    have b2 := norm_integral_e_mul_le (u * w * x)
    refine ⟨by linarith, ?_⟩
    have hax : |u * w * x| = |u| * (w * x) := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < w),
        abs_of_pos (by linarith [hx.1] : (0:ℝ) < x)]; ring
    rw [hax] at b2
    have hwx : 0.49 ≤ w * x := by nlinarith [hx.1]
    have hn := norm_nonneg (∫ y in (1/2 : ℝ)..1, e (u * w * x * y))
    have hpi : 1 / π < 1 / 3 := by
      rw [div_lt_div_iff₀ pi_pos (by norm_num)]; linarith [pi_gt_three]
    have : ‖∫ y in (1/2 : ℝ)..1, e (u * w * x * y)‖ * |u| * 0.49 ≤ 1 / 3 := by
      have := mul_le_mul_of_nonneg_left hwx (mul_nonneg hn (abs_nonneg u))
      nlinarith
    nlinarith
  have t1 : ‖T‖ ≤ 1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2)
      (fun x hx => (inner x hx).1)
    rw [show |(1:ℝ) - 1/2| = 1/2 by norm_num] at this
    linarith
  have t2 : ‖T‖ * |u| ≤ 3 / 2 := by
    rcases eq_or_ne u 0 with rfl | hu
    · simp only [abs_zero, mul_zero]; norm_num
    have hu' := abs_pos.mpr hu
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 / |u|)
      (a := 1/2) (b := 1) (f := fun x => ∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y))
      (fun x hx => by rw [le_div_iff₀ hu']; exact (inner x hx).2)
    rw [show |(1:ℝ) - 1/2| = 1/2 by norm_num] at this
    calc ‖T‖ * |u| ≤ 3 / |u| * (1/2) * |u| := by gcongr
      _ = 3 / 2 := by field_simp
  exact ⟨t1, t2⟩

namespace Setup
variable (σ : Setup)

theorem iBound (hb : σ.Basic) (u : ℝ) : ‖σ.Imod u‖ ≤ 1 ∧ ‖σ.Imod u‖ * |u| ≤ 3 / 2 := by
  have hpos := σ.Pi_card_pos hb
  have hP : (0 : ℝ) < (σ.Pi.card : ℝ) ^ 2 := by positivity
  have hsum : ‖σ.Imod u‖ ≤ (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi,
      ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * σ.V q * σ.V q' * x * y)‖) /
        (σ.Pi.card : ℝ) ^ 2 := by
    rw [Imod, norm_div, norm_pow, Complex.norm_natCast]
    gcongr
    exact (norm_sum_le _ _).trans (sum_le_sum fun q _ => norm_sum_le _ _)
  have hterm : ∀ q ∈ σ.Pi, ∀ q' ∈ σ.Pi,
      ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * σ.V q * σ.V q' * x * y)‖ ≤ 1 ∧
      ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * σ.V q * σ.V q' * x * y)‖ * |u| ≤
        3 / 2 := by
    intro q hq q' hq'
    have := norm_term_le2 u (σ.V q * σ.V q') (σ.V_mul_mem hb hq hq').1
    simpa only [mul_assoc] using this
  have hcard : ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, (1 : ℝ) = (σ.Pi.card : ℝ) ^ 2 := by simp [sq]
  constructor
  · refine hsum.trans ?_
    rw [div_le_one hP, ← hcard]
    exact sum_le_sum fun q hq => sum_le_sum fun q' hq' => (hterm q hq q' hq').1
  · calc ‖σ.Imod u‖ * |u| ≤ (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi,
          ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * σ.V q * σ.V q' * x * y)‖) /
            (σ.Pi.card : ℝ) ^ 2 * |u| := by gcongr
      _ = (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi,
          ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * σ.V q * σ.V q' * x * y)‖ * |u|) /
            (σ.Pi.card : ℝ) ^ 2 := by rw [div_mul_eq_mul_div, sum_mul]; simp_rw [sum_mul]
      _ ≤ (σ.Pi.card : ℝ) ^ 2 * (3 / 2) / (σ.Pi.card : ℝ) ^ 2 := by
          gcongr
          rw [← hcard, sum_mul]
          refine sum_le_sum fun q hq => ?_
          rw [sum_mul]
          exact sum_le_sum fun q' hq' => by simpa using (hterm q hq q' hq').2
      _ = 3 / 2 := by field_simp

/-- `|I(u)| (1+|u|) ≤ 5/2`, so `∫_{-L}^{L} |I|^2 ≤ 25/2`. -/
theorem integral_I_sq (hb : σ.Basic) (L : ℝ) (hL : 0 ≤ L) :
    ∫ u in -L..L, ‖σ.Imod u‖ ^ 2 ≤ 25 / 2 := by
  have hc : Continuous fun u => ‖σ.Imod u‖ ^ 2 := σ.continuous_Imod.norm.pow 2
  have hpt : ∀ u, ‖σ.Imod u‖ ^ 2 ≤ 25 / 4 * (1 + |u|) ^ (-(2 : ℝ)) := by
    intro u
    obtain ⟨h1, h2⟩ := σ.iBound hb u
    have hn := norm_nonneg (σ.Imod u)
    have hu : (0 : ℝ) < 1 + |u| := by positivity
    rw [rpow_neg hu.le, rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h3 : ‖σ.Imod u‖ * (1 + |u|) ≤ 5 / 2 := by nlinarith
    have h4 : 0 ≤ ‖σ.Imod u‖ * (1 + |u|) := by positivity
    nlinarith
  have := tail_bound (g := fun u => ((‖σ.Imod u‖ ^ 2 : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hc)
    le_rfl hL (p := 2) (K := 25 / 4) (by norm_num) (fun u _ _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hpt u)
  simp only [neg_zero, intervalIntegral.integral_same, sub_zero, add_zero, one_rpow] at this
  rw [intervalIntegral.integral_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun u _ => by positivity)]
    at this
  norm_num at this
  linarith

end Setup
end Young.Filler
