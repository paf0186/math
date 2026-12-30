/- Source: claude-short-khale, WithBV/ShortKhale/MeanFourier.lean. -/
import Mathlib

/-!
# The Fourier side of (short): deduction.tex Section 5

In the variable `u = log t`, the error `S(t)/t - M(t)/t` is a finite sum of
translates of `gt(w) = φ(-Tw) e^{-w}` and of the convolution `βc ⋆ gt`, with
`βc(v) = b(e^v/T)`. Its Fourier transform is `P · 𝓕gt · (B - B_0)`, and
Plancherel turns the mean square into an integral of that product.
-/

open Real Complex Finset MeasureTheory

noncomputable section

namespace ShortKhale

/-- `gt(w) = φ(-Tw) e^{-w}`. -/
def gt (T : ℝ) (φ : ℝ → ℝ) (w : ℝ) : ℂ := ((φ (-(T * w)) * Real.exp (-w) : ℝ) : ℂ)

/-- `βc(v) = b(e^v/T)`. -/
def βc (T : ℝ) (b : ℝ → ℝ) (v : ℝ) : ℂ := ((b (Real.exp v / T) : ℝ) : ℂ)

/-- `Hc = βc ⋆ gt`, i.e. `Hc(x) = ∫ βc(t) gt(x - t) dt`. -/
def Hc (T : ℝ) (φ b : ℝ → ℝ) : ℝ → ℂ :=
  convolution (βc T b) (gt T φ) (ContinuousLinearMap.lsmul ℂ ℂ) volume

/-- The large prime sum in physical space. -/
def Dq (T : ℝ) (φ : ℝ → ℝ) (Rq : Finset ℕ) (cq : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ q ∈ Rq, cq q * gt T φ (u - Real.log q)

def Fq (T : ℝ) (φ b : ℝ → ℝ) (Rq : Finset ℕ) (cq : ℕ → ℂ) (κ : ℂ) (u : ℝ) : ℂ :=
  Dq T φ Rq cq u - κ * Hc T φ b u

def FF (T : ℝ) (φ b : ℝ → ℝ) (Rq : Finset ℕ) (cq : ℕ → ℂ) (κ : ℂ) (RL : Finset ℕ)
    (aL : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ L ∈ RL, aL L * Fq T φ b Rq cq κ (u - Real.log L)

/-- The phase `e^{-2πi c ξ}`. -/
def ph (c ξ : ℝ) : ℂ := Complex.exp (((-2 * π * c * ξ : ℝ) : ℂ) * I)

/-! ### Smoothness and compact support -/

lemma hcs_translate {f : ℝ → ℂ} (hf : HasCompactSupport f) (c : ℝ) :
    HasCompactSupport (fun u => f (u - c)) :=
  hf.comp_homeomorph (Homeomorph.subRight c)

lemma hcs_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma hcs_const_mul {f : ℝ → ℂ} (hf : HasCompactSupport f) (c : ℂ) :
    HasCompactSupport (fun u => c * f u) := hf.mul_left

variable {T : ℝ} {φ b : ℝ → ℝ}

lemma gt_contDiff (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gt T φ) := by
  unfold gt
  apply ofRealCLM.contDiff.comp
  exact (hφ.comp (contDiff_const.mul contDiff_id).neg).mul (Real.contDiff_exp.comp contDiff_neg)

lemma hcs_bound {f : ℝ → ℝ} (hf : HasCompactSupport f) : ∃ R > 0, ∀ s, R < |s| → f s = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun s hs => ?_⟩
  by_contra h
  have := hR (subset_tsupport f h)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith [le_max_left R 1]

lemma gt_eq_zero (hT : 0 < T) {R : ℝ} (hR : ∀ s, R < |s| → φ s = 0) {w : ℝ}
    (hw : R / T < |w|) : gt T φ w = 0 := by
  have : R < |-(T * w)| := by
    rw [abs_neg, abs_mul, abs_of_pos hT]; rwa [div_lt_iff₀ hT, mul_comm] at hw
  simp [gt, hR _ this]

lemma gt_hcs (hT : 0 < T) (hφc : HasCompactSupport φ) : HasCompactSupport (gt T φ) := by
  obtain ⟨R, hR0, hR⟩ := hcs_bound hφc
  have hRT : 0 < R / T := div_pos hR0 hT
  refine HasCompactSupport.intro (isCompact_Icc (a := -(R / T)) (b := R / T)) fun w hw => ?_
  apply gt_eq_zero hT hR
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
  rcases hw with hw | hw
  · rw [abs_of_neg (by linarith)]
    linarith
  · exact hw.trans_le (le_abs_self w)

lemma βc_contDiff (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (βc T b) := by
  unfold βc
  exact ofRealCLM.contDiff.comp (hb.comp (Real.contDiff_exp.div_const T))

lemma βc_eq_zero (hT : 0 < T) (hb : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3)) {v : ℝ}
    (hv : v ∉ Set.Icc (Real.log (T / 10)) (Real.log (T / 3))) : βc T b v = 0 := by
  simp only [βc, ofReal_eq_zero]
  by_contra h
  have := hb h
  rw [Set.mem_Ioo, lt_div_iff₀ hT, div_lt_iff₀ hT] at this
  apply hv
  constructor
  · rw [Real.log_le_iff_le_exp (by positivity)]; linarith
  · rw [Real.le_log_iff_exp_le (by positivity)]; linarith

lemma βc_hcs (hT : 0 < T) (hb : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3)) :
    HasCompactSupport (βc T b) :=
  HasCompactSupport.intro isCompact_Icc fun v hv => βc_eq_zero hT hb hv

lemma Hc_contDiff (hT : 0 < T) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Hc T φ b) := by
  have e : Hc T φ b = MeasureTheory.convolution (βc T b) (gt T φ) (ContinuousLinearMap.lsmul ℝ ℂ) volume := by
    ext x; simp [Hc, MeasureTheory.convolution]
  rw [e]
  exact (gt_hcs hT hφc).contDiff_convolution_right _
    (βc_contDiff (T := T) hb).continuous.locallyIntegrable (gt_contDiff hφ)

lemma Hc_hcs (hT : 0 < T) (hφc : HasCompactSupport φ)
    (hbs : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3)) : HasCompactSupport (Hc T φ b) :=
  (βc_hcs hT hbs).convolution _ (gt_hcs hT hφc)

/-- The standing hypotheses on `φ` and `b`. -/
structure Std (T : ℝ) (φ b : ℝ → ℝ) : Prop where
  hT : 0 < T
  hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  hφc : HasCompactSupport φ
  hb : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b
  hbs : Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3)

variable (Rq : Finset ℕ) (cq : ℕ → ℂ) (κ : ℂ) (RL : Finset ℕ) (aL : ℕ → ℂ)

lemma contDiff_translate {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => f (u - c)) :=
  hf.comp (contDiff_id.sub contDiff_const)

lemma Fq_contDiff (h : Std T φ b) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Fq T φ b Rq cq κ) := by
  unfold Fq Dq
  refine ContDiff.sub (ContDiff.sum fun q _ => contDiff_const.mul
    (contDiff_translate (gt_contDiff h.hφ) _)) (contDiff_const.mul
      (Hc_contDiff h.hT h.hφ h.hφc h.hb))

lemma Fq_hcs (h : Std T φ b) : HasCompactSupport (Fq T φ b Rq cq κ) := by
  unfold Fq Dq
  exact (hcs_sum Rq _ fun q _ => hcs_const_mul (hcs_translate (gt_hcs h.hT h.hφc) _) _).sub
    (hcs_const_mul (Hc_hcs h.hT h.hφc h.hbs) _)

lemma FF_contDiff (h : Std T φ b) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FF T φ b Rq cq κ RL aL) := by
  unfold FF
  exact ContDiff.sum fun L _ => contDiff_const.mul (contDiff_translate (Fq_contDiff Rq cq κ h) _)

lemma FF_hcs (h : Std T φ b) : HasCompactSupport (FF T φ b Rq cq κ RL aL) := by
  unfold FF
  exact hcs_sum RL _ fun L _ => hcs_const_mul (hcs_translate (Fq_hcs Rq cq κ h) _) _

/-! ### Fourier transforms -/

open FourierTransform

lemma integrable_of_cd {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hc

lemma fourier_translate (f : ℝ → ℂ) (c ξ : ℝ) :
    𝓕 (fun u => f (u - c)) ξ = ph c ξ * 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  set h : ℝ → ℂ := fun w => Complex.exp (((-2 * π * (w + c) * ξ : ℝ) : ℂ) * I) • f w
  have e1 : ∀ u : ℝ, Complex.exp (((-2 * π * u * ξ : ℝ) : ℂ) * I) • f (u - c) = h (u - c) := by
    intro u; simp only [h, sub_add_cancel]
  simp_rw [e1]
  rw [integral_sub_right_eq_self h c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [h, ph, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma fourier_const_mul (f : ℝ → ℂ) (c : ℂ) (ξ : ℝ) :
    𝓕 (fun u => c * f u) ξ = c * 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul]; ring

lemma fourier_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Integrable (f i))
    (ξ : ℝ) : 𝓕 (fun u => ∑ i ∈ s, f i u) ξ = ∑ i ∈ s, 𝓕 (f i) ξ := by
  simp_rw [Real.fourier_real_eq, smul_sum]
  exact integral_finsetSum s fun i hi =>
    (Real.fourierIntegral_convergent_iff (f := f i) ξ).mpr (hf i hi) |>.congr
      (Filter.Eventually.of_forall fun v => by simp [mul_comm])

lemma fourier_sub (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun u => f u - g u) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp_rw [Real.fourier_real_eq, smul_sub]
  refine integral_sub ?_ ?_
  · exact (Real.fourierIntegral_convergent_iff (f := f) ξ).mpr hf |>.congr
      (Filter.Eventually.of_forall fun v => by simp [mul_comm])
  · exact (Real.fourierIntegral_convergent_iff (f := g) ξ).mpr hg |>.congr
      (Filter.Eventually.of_forall fun v => by simp [mul_comm])

lemma plancherel {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) : ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  (hc.toSchwartzMap hf).integral_norm_sq_fourier

variable {Rq cq κ RL aL}

lemma fourier_Dq (h : Std T φ b) (ξ : ℝ) :
    𝓕 (Dq T φ Rq cq) ξ = (∑ q ∈ Rq, cq q * ph (Real.log q) ξ) * 𝓕 (gt T φ) ξ := by
  have hg := integrable_of_cd (gt_contDiff (T := T) h.hφ) (gt_hcs h.hT h.hφc)
  unfold Dq
  rw [fourier_sum Rq (fun q u => cq q * gt T φ (u - Real.log q)) (fun q _ =>
    (hg.comp_sub_right _).const_mul _), sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [fourier_const_mul (fun u => gt T φ (u - Real.log q)), fourier_translate]
  ring

lemma fourier_Hc (h : Std T φ b) (ξ : ℝ) :
    𝓕 (Hc T φ b) ξ = 𝓕 (βc T b) ξ * 𝓕 (gt T φ) ξ := by
  have hg := integrable_of_cd (gt_contDiff (T := T) h.hφ) (gt_hcs h.hT h.hφc)
  have hβ := integrable_of_cd (βc_contDiff (T := T) h.hb) (βc_hcs h.hT h.hbs)
  exact Real.fourier_smul_convolution_eq hβ hg ξ

lemma fourier_Fq (h : Std T φ b) (ξ : ℝ) :
    𝓕 (Fq T φ b Rq cq κ) ξ =
      ((∑ q ∈ Rq, cq q * ph (Real.log q) ξ) - κ * 𝓕 (βc T b) ξ) * 𝓕 (gt T φ) ξ := by
  have hg := integrable_of_cd (gt_contDiff (T := T) h.hφ) (gt_hcs h.hT h.hφc)
  have hD : Integrable (Dq T φ Rq cq) := by
    unfold Dq
    exact integrable_finsetSum Rq fun q _ => (hg.comp_sub_right _).const_mul _
  have hH := integrable_of_cd (Hc_contDiff h.hT h.hφ h.hφc h.hb) (Hc_hcs h.hT h.hφc h.hbs)
  unfold Fq
  rw [fourier_sub _ _ hD (hH.const_mul κ), fourier_const_mul, fourier_Dq h, fourier_Hc h]
  ring

lemma fourier_FF (h : Std T φ b) (ξ : ℝ) :
    𝓕 (FF T φ b Rq cq κ RL aL) ξ =
      (∑ L ∈ RL, aL L * ph (Real.log L) ξ) * 𝓕 (Fq T φ b Rq cq κ) ξ := by
  have hF := integrable_of_cd (Fq_contDiff Rq cq κ h) (Fq_hcs Rq cq κ h)
  unfold FF
  rw [fourier_sum RL (fun L u => aL L * Fq T φ b Rq cq κ (u - Real.log L)) (fun L _ =>
    (hF.comp_sub_right _).const_mul _), sum_mul]
  refine sum_congr rfl fun L _ => ?_
  rw [fourier_const_mul (fun u => Fq T φ b Rq cq κ (u - Real.log L)), fourier_translate]
  ring

end ShortKhale
