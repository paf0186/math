/- Source: claude-short-khale, WithBV/ShortKhale/ContourMellin.lean. -/
import WithBV.ShortKhale.Core

/-!
# The Mellin transform of the cutoff `b`

`bhat b s = int_0^infty b(t) t^(s-1) dt` is entire, decays like `1/(1 + tau^2)` on
`-1 <= Re s <= 1`, inverts on `Re s = 1`, and gives the main term `Bmain`.
-/

open Real Complex Filter MeasureTheory Set Topology

namespace ShortKhale

open Review.Almost

/-- The Mellin transform of `b`. -/
noncomputable def bhat (b : ℝ → ℝ) (s : ℂ) : ℂ := mellin (fun t => ((b t : ℝ) : ℂ)) s

lemma AdmB.eq_zero_of_lt {b : ℝ → ℝ} (hb : AdmB b) {t : ℝ} (ht : t ≤ 1 / 10) : b t = 0 := by
  by_contra h
  exact absurd (hb.2.2.1 h).1 (not_lt.mpr ht)

lemma AdmB.eq_zero_of_gt {b : ℝ → ℝ} (hb : AdmB b) {t : ℝ} (ht : 1 / 3 ≤ t) : b t = 0 := by
  by_contra h
  exact absurd (hb.2.2.1 h).2 (not_lt.mpr ht)

lemma AdmB.ev_bot {b : ℝ → ℝ} (hb : AdmB b) :
    (fun t => ((b t : ℝ) : ℂ)) =ᶠ[𝓝[>] 0] 0 := by
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with t ht
  simp [hb.eq_zero_of_lt ht.le]

lemma AdmB.ev_top {b : ℝ → ℝ} (hb : AdmB b) :
    (fun t => ((b t : ℝ) : ℂ)) =ᶠ[atTop] 0 := by
  filter_upwards [eventually_ge_atTop (1 / 3 : ℝ)] with t ht
  simp [hb.eq_zero_of_gt ht]

lemma AdmB.locInt {b : ℝ → ℝ} (hb : AdmB b) :
    LocallyIntegrableOn (fun t => ((b t : ℝ) : ℂ)) (Ioi 0) :=
  (continuous_ofReal.comp hb.1.continuous).locallyIntegrable.locallyIntegrableOn _

lemma AdmB.mellinConvergent {b : ℝ → ℝ} (hb : AdmB b) (s : ℂ) :
    MellinConvergent (fun t => ((b t : ℝ) : ℂ)) s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) hb.locInt
    (hb.ev_top.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith)
    (hb.ev_bot.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith)

lemma AdmB.bhat_differentiable {b : ℝ → ℝ} (hb : AdmB b) : Differentiable ℂ (bhat b) := fun s =>
  mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) hb.locInt
    (hb.ev_top.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith)
    (hb.ev_bot.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith)

/-- `bhat` as an interval integral over `[1/20, 1/2]`. -/
lemma bhat_eq_interval {b : ℝ → ℝ} (hb : AdmB b) (s : ℂ) :
    bhat b s = ∫ t in (1 / 20 : ℝ)..(1 / 2), ((b t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
  have hsub : Ioc (1 / 20 : Real) (1 / 2) ⊆ Ioi 0 := by
    intro t ht
    exact lt_trans (by norm_num : (0 : Real) < 1 / 20) ht.1
  rw [bhat, mellin, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    simp [smul_eq_mul, mul_comm]
  · intro t ht
    simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht.2 with h | h
    · have : b t = 0 := hb.eq_zero_of_lt (by linarith)
      simp [this]
    · have : b t = 0 := hb.eq_zero_of_gt (by linarith)
      simp [this]

lemma AdmB.deriv_eq_zero {b : ℝ → ℝ} (hb : AdmB b) {t : ℝ} (ht : t < 1 / 10 ∨ 1 / 3 < t) :
    deriv b t = 0 := by
  rcases ht with ht | ht
  · have : b =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with x hx using hb.eq_zero_of_lt hx.le
    rw [this.deriv_eq]; simp
  · have : b =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with x hx using hb.eq_zero_of_gt hx.le
    rw [this.deriv_eq]; simp

lemma AdmB.contDiff_deriv {b : ℝ → ℝ} (hb : AdmB b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv b) :=
  (contDiff_infty_iff_deriv.mp hb.1).2

lemma AdmB.contDiff_deriv2 {b : ℝ → ℝ} (hb : AdmB b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (deriv b)) :=
  (contDiff_infty_iff_deriv.mp hb.contDiff_deriv).2

/-- One integration by parts on `[1/20, 1/2]` against `t^r`, for `f` vanishing at the ends. -/
lemma ibp_step (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hf0 : f (1 / 20) = 0) (hf1 : f (1 / 2) = 0) (r : ℂ) (hr : r ≠ -1) :
    ∫ t in (1 / 20 : ℝ)..(1 / 2), ((f t : ℝ) : ℂ) * (t : ℂ) ^ r =
      -((r + 1)⁻¹ * ∫ t in (1 / 20 : ℝ)..(1 / 2), ((f' t : ℝ) : ℂ) * (t : ℂ) ^ (r + 1)) := by
  have hpos : ∀ t ∈ Ioo (min (1 / 20 : ℝ) (1 / 2)) (max (1 / 20) (1 / 2)), t ≠ 0 := by
    intro t ht
    rw [min_eq_left (by norm_num)] at ht
    exact (lt_trans (by norm_num) ht.1).ne'
  have hr1 : r + 1 ≠ 0 := by
    intro h; apply hr; linear_combination h
  have hcpow : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (r + 1) / (r + 1)) (uIcc (1 / 20) (1 / 2)) := by
    apply ContinuousOn.div_const
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (by linarith [ht.1]))).comp
      continuous_ofReal.continuousAt
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t => ((f t : ℝ) : ℂ)) (u' := fun t => ((f' t : ℝ) : ℂ))
    (v := fun y : ℝ => (y : ℂ) ^ (r + 1) / (r + 1)) (v' := fun t : ℝ => (t : ℂ) ^ r)
    (a := 1 / 20) (b := 1 / 2)
    ((continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt)).continuousOn)
    hcpow
    (fun t _ => (hf t).ofReal_comp)
    (fun t ht => hasDerivAt_ofReal_cpow_const' (hpos t ht) hr)
    ((continuous_ofReal.comp hf').intervalIntegrable _ _)
    (by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      apply ContinuousAt.continuousWithinAt
      exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (by linarith [ht.1]))).comp
        continuous_ofReal.continuousAt)
  rw [key, hf0, hf1]
  simp only [ofReal_zero, zero_mul, sub_zero, zero_sub]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  field_simp

/-- Two integrations by parts. -/
lemma bhat_eq_deriv2 {b : ℝ → ℝ} (hb : AdmB b) (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    bhat b s = (s * (s + 1))⁻¹ *
      ∫ t in (1 / 20 : ℝ)..(1 / 2), ((deriv (deriv b) t : ℝ) : ℂ) * (t : ℂ) ^ (s + 1) := by
  have hd1 : ∀ t, HasDerivAt b (deriv b t) t := fun t =>
    (hb.1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd2 : ∀ t, HasDerivAt (deriv b) (deriv (deriv b) t) t := fun t =>
    (hb.contDiff_deriv.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [bhat_eq_interval hb,
    ibp_step b (deriv b) hd1 (hb.contDiff_deriv.continuous)
      (hb.eq_zero_of_lt (by norm_num)) (hb.eq_zero_of_gt (by norm_num)) (s - 1)
      (by intro h; apply hs0; linear_combination h),
    show s - 1 + 1 = s by ring,
    ibp_step (deriv b) (deriv (deriv b)) hd2 (hb.contDiff_deriv2.continuous)
      (hb.deriv_eq_zero (by norm_num)) (hb.deriv_eq_zero (by norm_num)) s hs1]
  rw [mul_inv]
  ring

/-- `|bhat(sigma + i tau)| <= K/(1 + tau^2)` for `-1 <= sigma <= 1`. -/
lemma bhat_bound {b : ℝ → ℝ} (hb : AdmB b) :
    ∃ K > (0 : ℝ), ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → ‖bhat b s‖ ≤ K / (1 + s.im ^ 2) := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := b) (s := Icc (1 / 20 : ℝ) (1 / 2)) hb.1.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv (deriv b)) (s := Icc (1 / 20 : ℝ) (1 / 2)) hb.contDiff_deriv2.continuous.continuousOn
  set K := 2 * |M2| + 800 * |M0| + 1 with hK
  refine ⟨K, by positivity, fun s hs1 hs2 => ?_⟩
  have hint : ∀ t ∈ uIoc (1 / 20 : ℝ) (1 / 2), 0 < t := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    exact lt_trans (by norm_num) ht.1
  have hIcc : ∀ t ∈ uIoc (1 / 20 : ℝ) (1 / 2), t ∈ Icc (1 / 20 : ℝ) (1 / 2) := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    exact ⟨ht.1.le, ht.2⟩
  have hden : 0 < 1 + s.im ^ 2 := by positivity
  by_cases hτ : 1 ≤ |s.im|
  · have hs0 : s ≠ 0 := by
      intro h; rw [h] at hτ; simp at hτ; linarith
    have hs1' : s ≠ -1 := by
      intro h; rw [h] at hτ; simp at hτ; linarith
    rw [bhat_eq_deriv2 hb s hs0 hs1', norm_mul, norm_inv, norm_mul]
    have hI : ‖∫ t in (1 / 20 : ℝ)..(1 / 2), ((deriv (deriv b) t : ℝ) : ℂ) * (t : ℂ) ^ (s + 1)‖ ≤
        |M2| * |(1 / 2 : ℝ) - 1 / 20| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht0 := hint t ht
      rw [norm_mul, Complex.norm_real, norm_cpow_eq_rpow_re_of_pos ht0]
      have h1 : ‖deriv (deriv b) t‖ ≤ |M2| := (hM2 t (hIcc t ht)).trans (le_abs_self _)
      have h2 : t ^ (s + 1).re ≤ 1 := by
        apply Real.rpow_le_one ht0.le (by have := (hIcc t ht).2; linarith)
        simp; linarith
      calc ‖deriv (deriv b) t‖ * t ^ (s + 1).re ≤ |M2| * 1 :=
            mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
        _ = |M2| := mul_one _
    have hsn : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hs1n : |s.im| ≤ ‖s + 1‖ := by
      have := Complex.abs_im_le_norm (s + 1); simpa using this
    have hprod : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      rw [← sq_abs]; nlinarith [abs_nonneg s.im]
    have hprodpos : 0 < ‖s‖ * ‖s + 1‖ := by nlinarith
    have hhalf : (1 + s.im ^ 2) / 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have : 1 ≤ s.im ^ 2 := by rw [← sq_abs]; nlinarith
      linarith
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 20)] at hI
    calc (‖s‖ * ‖s + 1‖)⁻¹ * ‖∫ t in (1 / 20 : ℝ)..(1 / 2),
          ((deriv (deriv b) t : ℝ) : ℂ) * (t : ℂ) ^ (s + 1)‖
        ≤ ((1 + s.im ^ 2) / 2)⁻¹ * |M2| := by
          apply mul_le_mul (inv_anti₀ (by positivity) hhalf) (hI.trans (by nlinarith [abs_nonneg M2]))
            (norm_nonneg _) (by positivity)
      _ = 2 * |M2| / (1 + s.im ^ 2) := by field_simp
      _ ≤ K / (1 + s.im ^ 2) := by
          apply div_le_div_of_nonneg_right _ hden.le
          rw [hK]; nlinarith [abs_nonneg M0]
  · push Not at hτ
    rw [bhat_eq_interval hb]
    have hI : ‖∫ t in (1 / 20 : ℝ)..(1 / 2), ((b t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)‖ ≤
        (400 * |M0|) * |(1 / 2 : ℝ) - 1 / 20| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht0 := hint t ht
      have htI := hIcc t ht
      rw [norm_mul, Complex.norm_real, norm_cpow_eq_rpow_re_of_pos ht0]
      have h1 : ‖b t‖ ≤ |M0| := (hM0 t htI).trans (le_abs_self _)
      have h2 : t ^ (s - 1).re ≤ 400 := by
        have hre : (s - 1).re = s.re - 1 := by simp
        rw [hre]
        calc t ^ (s.re - 1) ≤ t ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith [htI.2]) (by linarith)
          _ = (t ^ 2)⁻¹ := by rw [Real.rpow_neg ht0.le]; norm_cast
          _ ≤ ((1 / 20) ^ 2)⁻¹ := by
              apply inv_anti₀ (by norm_num)
              exact pow_le_pow_left₀ (by norm_num) htI.1 2
          _ = 400 := by norm_num
      calc ‖b t‖ * t ^ (s - 1).re ≤ |M0| * 400 :=
            mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
        _ = 400 * |M0| := by ring
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 - 1 / 20)] at hI
    have hsq : s.im ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s.im]
    calc _ ≤ 400 * |M0| * (1 / 2 - 1 / 20) := hI
      _ ≤ 800 * |M0| / (1 + s.im ^ 2) := by
          rw [le_div_iff₀ hden]; nlinarith [abs_nonneg M0]
      _ ≤ K / (1 + s.im ^ 2) := by
          apply div_le_div_of_nonneg_right _ hden.le
          rw [hK]; nlinarith [abs_nonneg M2]

end ShortKhale
