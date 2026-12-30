/- Source: claude-short-khale, WithBV/ShortKhale/MeanBounds.lean. -/
import WithBV.ShortKhale.MeanFourier

/-!
# Bounds for `𝓕 gt` and for the physical-space mean square of `Fq`
-/

open Real Complex Finset MeasureTheory FourierTransform

noncomputable section

namespace ShortKhale

variable {T : ℝ} {φ b : ℝ → ℝ}

lemma hcs_tsupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ R > 0, ∀ s, R < |s| → s ∉ tsupport f := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun s hs h => ?_⟩
  have := hR h
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith [le_max_left R 1]

lemma integral_comp_negmul (f : ℝ → ℝ) (hT : 0 < T) :
    ∫ w, f (-(T * w)) = (∫ s, f s) / T := by
  have := Measure.integral_comp_mul_left f (-T)
  simp only [neg_mul] at this ⊢
  rw [show (fun w => f (-(T * w))) = fun w => f (-T * w) by ext w; ring_nf] at *
  rw [this, abs_inv, abs_neg, abs_of_pos hT, smul_eq_mul, inv_mul_eq_div]

/-- `‖𝓕 f ξ‖ ≤ ∫ ‖f‖`. -/
lemma norm_fourier_le (f : ℝ → ℂ) (ξ : ℝ) : ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext x; rw [Circle.norm_smul]

section
variable (h : Std T φ b)
include h

/-- A radius for the support of `φ` (and so of `φ'`). -/
lemma phi_rad : ∃ R > 0, (∀ s, R < |s| → φ s = 0) ∧ ∀ s, R < |s| → deriv φ s = 0 := by
  obtain ⟨R, hR0, hR⟩ := hcs_tsupport h.hφc
  refine ⟨R, hR0, fun s hs => image_eq_zero_of_notMem_tsupport (hR s hs), fun s hs => ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun h' => hR s hs (tsupport_deriv_subset h')

omit h in
lemma exp_neg_le {R w : ℝ} (hR : R ≤ T) (hT : 0 < T) (hw : |T * w| ≤ R) : Real.exp (-w) ≤ 3 := by
  have : |w| ≤ 1 := by
    rw [abs_mul, abs_of_pos hT] at hw
    by_contra hc; push Not at hc; nlinarith
  calc Real.exp (-w) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [neg_abs_le w])
    _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le

lemma gt_l1 {R : ℝ} (hR : ∀ s, R < |s| → φ s = 0) (hRT : R ≤ T) :
    ∫ w, ‖gt T φ w‖ ≤ 3 * (∫ s, |φ s|) / T := by
  have hpt : ∀ w, ‖gt T φ w‖ ≤ 3 * |φ (-(T * w))| := by
    intro w
    rw [gt, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hz : φ (-(T * w)) = 0
    · simp [hz]
    · have : |T * w| ≤ R := by
        by_contra hc; push Not at hc; exact hz (hR _ (by rwa [abs_neg]))
      have := exp_neg_le hRT h.hT this
      nlinarith [abs_nonneg (φ (-(T * w)))]
  have hint : Integrable (fun w => 3 * |φ (-(T * w))|) := by
    have hc : Continuous φ := h.hφ.continuous
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_)
    refine HasCompactSupport.intro (isCompact_Icc (a := -(|R| / T)) (b := |R| / T)) fun w hw => ?_
    have : R < |-(T * w)| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      rw [abs_neg, abs_mul, abs_of_pos h.hT]
      have hT := h.hT
      rcases hw with hw | hw
      · have : |R| / T < |w| := by
          rw [abs_of_neg (a := w) (by linarith [div_nonneg (abs_nonneg R) hT.le])]; linarith
        rw [div_lt_iff₀ hT] at this; linarith [le_abs_self R]
      · have : |R| / T < |w| := hw.trans_le (le_abs_self w)
        rw [div_lt_iff₀ hT] at this; linarith [le_abs_self R]
    simp [hR _ this]
  calc ∫ w, ‖gt T φ w‖ ≤ ∫ w, 3 * |φ (-(T * w))| :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
          (Filter.Eventually.of_forall hpt)
    _ = 3 * (∫ s, |φ s|) / T := by
        rw [integral_const_mul, integral_comp_negmul (fun s => |φ s|) h.hT, mul_div_assoc]

/-- The derivative of `gt`. -/
def gtd (T : ℝ) (φ : ℝ → ℝ) (w : ℝ) : ℝ :=
  deriv φ (-(T * w)) * (-T) * Real.exp (-w) + φ (-(T * w)) * (-Real.exp (-w))

lemma gt_hasDeriv (w : ℝ) : HasDerivAt (gt T φ) ((gtd T φ w : ℝ) : ℂ) w := by
  have hφd : HasDerivAt φ (deriv φ (-(T * w))) (-(T * w)) :=
    (h.hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun w : ℝ => -(T * w)) (-T) w := by
    have := hasDerivAt_mul_const (x := w) (-T)
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
  have h2 : HasDerivAt (fun w : ℝ => φ (-(T * w))) (deriv φ (-(T * w)) * (-T)) w :=
    hφd.comp w h1
  have h3 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-w)) w := by
    have := (Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)
    rw [mul_neg_one] at this; exact this
  exact (h2.mul h3).ofReal_comp

lemma gtd_bound {R : ℝ} (hR : ∀ s, R < |s| → φ s = 0) (hR' : ∀ s, R < |s| → deriv φ s = 0)
    (hRT : R ≤ T) (w : ℝ) :
    |gtd T φ w| ≤ 3 * (T * |deriv φ (-(T * w))|) + 3 * |φ (-(T * w))| := by
  have hT := h.hT
  by_cases hz : |T * w| ≤ R
  · have he := exp_neg_le hRT hT hz
    have he0 := Real.exp_pos (-w)
    unfold gtd
    calc |deriv φ (-(T * w)) * -T * Real.exp (-w) + φ (-(T * w)) * -Real.exp (-w)|
        ≤ |deriv φ (-(T * w)) * -T * Real.exp (-w)| + |φ (-(T * w)) * -Real.exp (-w)| :=
          abs_add_le _ _
      _ = T * |deriv φ (-(T * w))| * Real.exp (-w) + |φ (-(T * w))| * Real.exp (-w) := by
          simp only [abs_mul, abs_neg, abs_of_pos hT, abs_of_pos he0]; ring
      _ ≤ _ := by
          have a1 := abs_nonneg (deriv φ (-(T * w))); have a2 := abs_nonneg (φ (-(T * w)))
          nlinarith [mul_nonneg (mul_nonneg hT.le a1) (sub_nonneg.mpr he),
            mul_nonneg a2 (sub_nonneg.mpr he)]
  · push Not at hz
    have h1 := hR _ (by rwa [abs_neg])
    have h2 := hR' _ (by rwa [abs_neg])
    simp [gtd, h1, h2]

lemma fourier_gt_le_deriv {R : ℝ} (hR : ∀ s, R < |s| → φ s = 0)
    (hR' : ∀ s, R < |s| → deriv φ s = 0) (hRT : R ≤ T) (hT1 : 1 ≤ T) (ξ : ℝ) :
    2 * π * |ξ| * ‖𝓕 (gt T φ) ξ‖ ≤ 3 * (∫ s, |deriv φ s|) + 3 * ∫ s, |φ s| := by
  have hT := h.hT
  have hgc := gt_contDiff (T := T) h.hφ
  have hd : deriv (gt T φ) = fun w => ((gtd T φ w : ℝ) : ℂ) :=
    funext fun w => (gt_hasDeriv h w).deriv
  have hint : Integrable (gt T φ) := integrable_of_cd hgc (gt_hcs hT h.hφc)
  have hdi : Integrable (deriv (gt T φ)) :=
    (hgc.continuous_deriv (by simp)).integrable_of_hasCompactSupport (gt_hcs hT h.hφc).deriv
  have hF := Real.fourier_deriv hint (hgc.differentiable (by simp)) hdi
  have key := norm_fourier_le (deriv (gt T φ)) ξ
  rw [hF] at key
  simp only [smul_eq_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at key
  have hφ1 : Continuous (deriv φ) := h.hφ.continuous_deriv (by simp)
  -- ∫ |gtd| ≤ 3 ∫|φ'| + 3 ∫|φ|/T
  have hb : ∀ w, ‖deriv (gt T φ) w‖ ≤ 3 * (T * |deriv φ (-(T * w))|) + 3 * |φ (-(T * w))| := by
    intro w; rw [hd]; simp only [Complex.norm_real, Real.norm_eq_abs]
    exact gtd_bound h hR hR' hRT w
  have hcs : ∀ f : ℝ → ℝ, Continuous f → (∀ s, R < |s| → f s = 0) →
      Integrable (fun w => |f (-(T * w))|) := by
    intro f hf hfR
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_)
    refine HasCompactSupport.intro (isCompact_Icc (a := -(|R| / T)) (b := |R| / T)) fun w hw => ?_
    have : R < |-(T * w)| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
      rw [abs_neg, abs_mul, abs_of_pos hT]
      rcases hw with hw | hw
      · have : |R| / T < |w| := by
          rw [abs_of_neg (a := w) (by linarith [div_nonneg (abs_nonneg R) hT.le])]; linarith
        rw [div_lt_iff₀ hT] at this; linarith [le_abs_self R]
      · have : |R| / T < |w| := hw.trans_le (le_abs_self w)
        rw [div_lt_iff₀ hT] at this; linarith [le_abs_self R]
    simp [hfR _ this]
  have i1 := (hcs _ hφ1 hR').const_mul T |>.const_mul 3
  have i2 := (hcs _ h.hφ.continuous hR).const_mul 3
  have hI : ∫ w, ‖deriv (gt T φ) w‖ ≤
      3 * (∫ s, |deriv φ s|) + 3 * (∫ s, |φ s|) / T := by
    calc ∫ w, ‖deriv (gt T φ) w‖
        ≤ ∫ w, (3 * (T * |deriv φ (-(T * w))|) + 3 * |φ (-(T * w))|) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (i1.add i2) (Filter.Eventually.of_forall hb)
      _ = _ := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_comp_negmul (fun s => |deriv φ s|) hT,
            integral_comp_negmul (fun s => |φ s|) hT]
          field_simp
  have hφpos : 0 ≤ ∫ s, |φ s| := integral_nonneg fun _ => abs_nonneg _
  have : 3 * (∫ s, |φ s|) / T ≤ 3 * ∫ s, |φ s| := by
    rw [div_le_iff₀ hT]; nlinarith
  linarith

lemma fourier_gt_le_l1 {R : ℝ} (hR : ∀ s, R < |s| → φ s = 0) (hRT : R ≤ T) (ξ : ℝ) :
    ‖𝓕 (gt T φ) ξ‖ ≤ 3 * (∫ s, |φ s|) / T :=
  (norm_fourier_le _ ξ).trans (gt_l1 h hR hRT)

end

end ShortKhale
