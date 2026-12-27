/- Source: claude-six-products, Young/Six/Main.lean. -/
import Young.Filler.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The continuous model: decay of `I` and the singular integral

`iDecay` is the bound `|I(u)| <= 4/(1+|u|)` of Section 2.  `mainTerm` is the
lower bound for the singular integral: `I` is the Fourier transform of an
explicit continuous density `g`, so `∫ I^h e(-(h/2)u) du` is the `h`-fold
convolution of `g` at `h/2`, by Fourier inversion.
-/

open Real Finset MeasureTheory

namespace Young.Filler

theorem main_norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

theorem e_eq_exp (a y : ℝ) : e (a * y) = Complex.exp ((2 * π * Complex.I * a) * y) := by
  rw [e]; push_cast; ring_nf

/-- `|∫_{1/2}^1 e(ay) dy| * |a| <= 1/π`. -/
theorem norm_integral_e_mul_le (a : ℝ) :
    ‖∫ y in (1/2 : ℝ)..1, e (a * y)‖ * |a| ≤ 1 / π := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [pi_pos.le]
  have hc : (2 * π * Complex.I * a : ℂ) ≠ 0 := by
    simp [pi_ne_zero, ha, Complex.I_ne_zero]
  simp_rw [e_eq_exp]
  rw [integral_exp_mul_complex hc, norm_div]
  have hn : ‖(2 * π * Complex.I * a : ℂ)‖ = 2 * π * |a| := by
    simp [Complex.norm_I, abs_of_pos pi_pos]
  have h1 : ‖Complex.exp (2 * π * Complex.I * a * ((1 : ℝ) : ℂ)) -
      Complex.exp (2 * π * Complex.I * a * ((1/2 : ℝ) : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := main_norm_e (a * 1); have := main_norm_e (a * (1/2))
    rw [e_eq_exp] at *
    linarith
  rw [hn, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) pi_pos]
  have := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ |a| * π)
  nlinarith [pi_pos]

theorem norm_integral_e_le (a : ℝ) : ‖∫ y in (1/2 : ℝ)..1, e (a * y)‖ ≤ 1 / 2 := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 1/2) (b := 1) (C := 1) (f := fun y => e (a * y)) (fun y _ => (main_norm_e _).le)
  norm_num at this ⊢
  linarith

/-- One term of `I`: `|∫∫ 4 e(c x y)| (1 + |u|) <= 4` when `c = w u`, `.98 <= w`. -/
theorem norm_term_le (u w : ℝ) (hw : 0.98 ≤ w) :
    ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y)‖ ≤ 4 / (1 + |u|) := by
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
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem main_continuous_e : Continuous e := by unfold e; fun_prop

/-! ### The density of one model product -/

/-- Given `x`, the density at `z` of `w x y` with `y` uniform on `[1/2,1]`, times the
density two of `x`. -/
noncomputable def K (w z x : ℝ) : ℝ :=
  if 1/2 ≤ x ∧ x ≤ 1 ∧ w * x / 2 ≤ z ∧ z ≤ w * x then 4 / (w * x) else 0

/-- The density of `w x y` with `x, y` uniform on `[1/2,1]`. -/
noncomputable def psi (w z : ℝ) : ℝ := ∫ x in (1/2 : ℝ)..1, K w z x

section psi
variable {w : ℝ}

theorem K_nonneg (hw : 0 < w) (z x : ℝ) : 0 ≤ K w z x := by
  unfold K; split_ifs with h
  · have : 0 < x := by linarith [h.1]
    positivity
  · exact le_rfl

theorem K_le (hw : 0 < w) (z x : ℝ) : K w z x ≤ 8 / w := by
  unfold K; split_ifs with h
  · rw [div_le_div_iff₀ (by nlinarith [h.1]) hw]; nlinarith [h.1]
  · positivity

theorem measurable_K (w : ℝ) : Measurable (fun p : ℝ × ℝ => K w p.1 p.2) := by
  unfold K
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  have c1 : Continuous fun p : ℝ × ℝ => w * p.2 / 2 := by fun_prop
  have c2 : Continuous fun p : ℝ × ℝ => w * p.2 := by fun_prop
  exact IsClosed.measurableSet ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
    ((isClosed_le c1 continuous_fst).inter (isClosed_le continuous_fst c2))))

theorem measurable_K_right (w z : ℝ) : Measurable (K w z) :=
  (measurable_K w).comp (measurable_const.prodMk measurable_id)

theorem K_intervalIntegrable (hw : 0 < w) (z a b : ℝ) : IntervalIntegrable (K w z) volume a b := by
  refine (intervalIntegrable_const (c := 8 / w)).mono_fun'
    (measurable_K_right w z).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  show ‖K w z x‖ ≤ 8 / w
  rw [Real.norm_of_nonneg (K_nonneg hw z x)]
  exact K_le hw z x

theorem psi_nonneg (hw : 0 < w) (z : ℝ) : 0 ≤ psi w z :=
  intervalIntegral.integral_nonneg (by norm_num) fun x _ => K_nonneg hw z x

theorem K_eq_zero (hw : 0 < w) (hw1 : w ≤ 1) {z : ℝ} (hz : z ∉ Set.Icc 0 1) (x : ℝ) :
    K w z x = 0 := by
  unfold K; split_ifs with h
  · exfalso; apply hz; constructor <;> nlinarith [h.1, h.2.1]
  · rfl

theorem psi_eq_zero (hw : 0 < w) (hw1 : w ≤ 1) {z : ℝ} (hz : z ∉ Set.Icc 0 1) : psi w z = 0 := by
  simp [psi, K_eq_zero hw hw1 hz]

theorem hasCompactSupport_psi (hw : 0 < w) (hw1 : w ≤ 1) : HasCompactSupport (psi w) :=
  HasCompactSupport.intro isCompact_Icc fun z hz => psi_eq_zero hw hw1 hz

theorem main_continuous_psi (hw : 0 < w) : Continuous (psi w) := by
  rw [continuous_iff_continuousAt]
  intro z0
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 8 / w)
    (Filter.Eventually.of_forall fun z => (measurable_K_right w z).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall fun x _ => ?_)
    intervalIntegrable_const ?_
  · rw [Real.norm_of_nonneg (K_nonneg hw z x)]; exact K_le hw z x
  have ae1 := Measure.ae_ne volume (2 * z0 / w)
  have ae2 := Measure.ae_ne volume (z0 / w)
  filter_upwards [ae1, ae2] with x h1 h2 _
  have n1 : z0 ≠ w * x / 2 := by
    intro h; apply h1; field_simp; linarith
  have n2 : z0 ≠ w * x := by
    intro h; apply h2; field_simp; linarith
  rcases lt_or_gt_of_ne n1 with c1 | c1
  · refine continuousAt_const.congr (f := fun _ => (0:ℝ)) ?_
    filter_upwards [Iio_mem_nhds c1] with z hz
    unfold K; rw [if_neg]; intro h; exact absurd h.2.2.1 (not_le.mpr hz)
  rcases lt_or_gt_of_ne n2 with c2 | c2
  · refine continuousAt_const.congr (f := fun _ => K w z0 x) ?_
    filter_upwards [Ioo_mem_nhds c1 c2] with z hz
    unfold K
    by_cases hx : 1/2 ≤ x ∧ x ≤ 1
    · rw [if_pos ⟨hx.1, hx.2, c1.le, c2.le⟩, if_pos ⟨hx.1, hx.2, hz.1.le, hz.2.le⟩]
    · rw [if_neg (fun h => hx ⟨h.1, h.2.1⟩), if_neg (fun h => hx ⟨h.1, h.2.1⟩)]
  · refine continuousAt_const.congr (f := fun _ => (0:ℝ)) ?_
    filter_upwards [Ioi_mem_nhds c2] with z hz
    unfold K; rw [if_neg]; intro h; exact absurd h.2.2.2 (not_le.mpr hz)

theorem one_le_psi (hw1 : 0.98 ≤ w) (hw2 : w ≤ 1) {z : ℝ} (hz1 : 0.35 ≤ z) (hz2 : z ≤ 0.65) :
    1 ≤ psi w z := by
  have hw : 0 < w := by linarith
  set lo := max (1/2 : ℝ) (z / w)
  set hi := min (1 : ℝ) (2 * z / w)
  have e1 : 0.7 ≤ 2 * z / w := by rw [le_div_iff₀ hw]; nlinarith
  have e2 : z / w ≤ 0.67 := by rw [div_le_iff₀ hw]; nlinarith
  have e3 : 0 ≤ z / w := by positivity
  have lo34 : lo ≤ 3/4 * hi := by
    simp only [lo, hi, max_le_iff, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4),
      le_min_iff]
    refine ⟨⟨by norm_num, by linarith⟩, by linarith, ?_⟩
    have : 2 * z / w = 2 * (z / w) := by ring
    linarith
  have hlo : 1/2 ≤ lo := le_max_left _ _
  have hhi : hi ≤ 1 := min_le_left _ _
  have hhi0 : 0.7 ≤ hi := le_min (by norm_num) e1
  have hlohi : lo ≤ hi := by linarith
  have step1 : ∫ x in lo..hi, K w z x ≤ psi w z :=
    intervalIntegral.integral_mono_interval hlo hlohi hhi
      (Filter.Eventually.of_forall fun x => K_nonneg hw z x) (K_intervalIntegrable hw z _ _)
  have step2 : ∫ x in lo..hi, (4 / (w * hi) : ℝ) ≤ ∫ x in lo..hi, K w z x := by
    refine intervalIntegral.integral_mono_on hlohi intervalIntegrable_const
      (K_intervalIntegrable hw z _ _) fun x hx => ?_
    have x1 : 1/2 ≤ x := hlo.trans hx.1
    have x2 : z / w ≤ x := (le_max_right _ _).trans hx.1
    have x3 : x ≤ 2 * z / w := hx.2.trans (min_le_right _ _)
    have x4 : x ≤ 1 := hx.2.trans hhi
    unfold K
    rw [if_pos ⟨x1, x4, by rw [le_div_iff₀ hw] at x3; linarith,
      by rw [div_le_iff₀ hw] at x2; linarith⟩]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hx.2 hw.le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at step2
  have : 1 ≤ (hi - lo) * (4 / (w * hi)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The Fourier transform of `psi w` is one term of `I`. -/
theorem psi_fourier_inner (hw : 0 < w) (u : ℝ) {x : ℝ} (hx : x ∈ Set.Ioc (1/2 : ℝ) 1) :
    ∫ z, (K w z x : ℂ) * e (u * z) = ∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hwx : 0 < w * x := by positivity
  have : (fun z => (K w z x : ℂ) * e (u * z)) =
      Set.indicator (Set.Icc (w * x / 2) (w * x)) (fun z => (4 / (w * x) : ℂ) * e (u * z)) := by
    ext z
    simp only [K, Set.indicator, Set.mem_Icc]
    by_cases h : w * x / 2 ≤ z ∧ z ≤ w * x
    · rw [if_pos ⟨hx.1.le, hx.2, h.1, h.2⟩, if_pos h]; push_cast; rfl
    · rw [if_neg (fun h' => h ⟨h'.2.2.1, h'.2.2.2⟩), if_neg h]; simp
  rw [this, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have cv := intervalIntegral.integral_comp_mul_left (fun z => e (u * z)) (a := 1/2) (b := 1)
    (ne_of_gt hwx)
  have : (fun y => e (u * w * x * y)) = fun y => e (u * (w * x * y)) := by
    ext y; congr 1; ring
  rw [this, cv, mul_one, show w * x * (1/2) = w * x / 2 by ring, Complex.real_smul]
  push_cast
  field_simp

theorem psi_fourier (hw : 0 < w) (hw1 : w ≤ 1) (u : ℝ) :
    ∫ z, (psi w z : ℂ) * e (u * z) =
      ∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * w * x * y) := by
  have h1 : ∀ z, (psi w z : ℂ) * e (u * z) =
      ∫ x in Set.Ioc (1/2 : ℝ) 1, (K w z x : ℂ) * e (u * z) := by
    intro z
    rw [psi, intervalIntegral.integral_of_le (by norm_num), integral_mul_const,
      integral_complex_ofReal]
  simp_rw [h1]
  rw [integral_integral_swap, intervalIntegral.integral_of_le (by norm_num)]
  · exact setIntegral_congr_fun measurableSet_Ioc fun x hx => psi_fourier_inner hw u hx
  · -- integrability on the product
    have meas : Measurable (Function.uncurry fun z x => (K w z x : ℂ) * e (u * z)) :=
      (Complex.measurable_ofReal.comp (measurable_K w)).mul
        ((main_continuous_e.comp (continuous_const.mul continuous_fst)).measurable)
    refine Integrable.mono' (g := (Set.Icc (0:ℝ) 1 ×ˢ Set.univ).indicator fun _ => 8 / w)
      ?_ meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    · rw [integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ)]
      refine integrableOn_const ?_
      rw [Measure.prod_prod]
      simp [Real.volume_Icc]
    · simp only [Function.uncurry, norm_mul, main_norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (K_nonneg hw _ _)]
      by_cases hz : p.1 ∈ Set.Icc (0:ℝ) 1
      · rw [Set.indicator_of_mem (Set.mk_mem_prod hz (Set.mem_univ _))]
        exact K_le hw _ _
      · rw [K_eq_zero hw hw1 hz, Set.indicator_of_notMem]
        exact fun h => hz h.1

end psi

namespace Setup
variable (σ : Setup)

theorem V_mul_mem (hb : σ.Basic) {q q' : Fin σ.k → ℕ} (hq : q ∈ σ.Pi) (hq' : q' ∈ σ.Pi) :
    0.98 ≤ σ.V q * σ.V q' ∧ σ.V q * σ.V q' ≤ 1 := by
  obtain ⟨a1, a2⟩ := hb.V_mem q hq
  obtain ⟨b1, b2⟩ := hb.V_mem q' hq'
  constructor <;> nlinarith

theorem iDecay (hb : σ.Basic) : σ.IDecay := by
  intro u
  rw [Imod, norm_div, norm_pow, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos σ.Pi.card with h0 | hpos
  · simp [h0]; positivity
  rw [div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun q hq => norm_sum_le _ _).trans ?_
  have : ∀ q ∈ σ.Pi, ∀ q' ∈ σ.Pi,
      ‖∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (u * σ.V q * σ.V q' * x * y)‖ ≤
        4 / (1 + |u|) := by
    intro q hq q' hq'
    have := norm_term_le u (σ.V q * σ.V q') (σ.V_mul_mem hb hq hq').1
    simpa only [mul_assoc] using this
  refine (sum_le_sum fun q hq => sum_le_sum fun q' hq' => this q hq q' hq').trans ?_
  simp [sum_const, sq]
  ring_nf; rfl

/-! ### The density `g` of one model product `A_0 A_0'` -/

theorem Pi_card_pos (hb : σ.Basic) : 0 < σ.Pi.card := by
  apply Finset.card_pos.mpr
  obtain ⟨p, hp⟩ := hb.P_nonempty
  exact ⟨fun _ => p, Fintype.mem_piFinset.mpr fun _ => hp⟩

noncomputable def g (z : ℝ) : ℝ :=
  (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, psi (σ.V q * σ.V q') z) / (σ.Pi.card : ℝ) ^ 2

theorem w_pos (hb : σ.Basic) {q q'} (hq : q ∈ σ.Pi) (hq' : q' ∈ σ.Pi) :
    0 < σ.V q * σ.V q' := by linarith [(σ.V_mul_mem hb hq hq').1]

theorem continuous_g (hb : σ.Basic) : Continuous σ.g := by
  unfold g
  refine Continuous.div_const ?_ _
  refine continuous_finset_sum _ fun q hq => continuous_finset_sum _ fun q' hq' => ?_
  exact main_continuous_psi (σ.w_pos hb hq hq')

theorem g_eq_zero (hb : σ.Basic) {z : ℝ} (hz : z ∉ Set.Icc 0 1) : σ.g z = 0 := by
  unfold g
  rw [Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun q' hq' =>
    psi_eq_zero (σ.w_pos hb hq hq') (σ.V_mul_mem hb hq hq').2 hz, zero_div]

theorem hasCompactSupport_g (hb : σ.Basic) : HasCompactSupport σ.g :=
  HasCompactSupport.intro isCompact_Icc fun _ hz => σ.g_eq_zero hb hz

theorem g_nonneg (hb : σ.Basic) (z : ℝ) : 0 ≤ σ.g z := by
  unfold g
  refine div_nonneg (Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun q' hq' => ?_)
    (by positivity)
  exact psi_nonneg (σ.w_pos hb hq hq') z

theorem one_le_g (hb : σ.Basic) {z : ℝ} (h1 : 0.35 ≤ z) (h2 : z ≤ 0.65) : 1 ≤ σ.g z := by
  unfold g
  have hc := σ.Pi_card_pos hb
  rw [le_div_iff₀ (by positivity)]
  calc (1 : ℝ) * (σ.Pi.card : ℝ) ^ 2 = ∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, (1 : ℝ) := by
        simp [sq]
    _ ≤ _ := Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun q' hq' =>
        one_le_psi (σ.V_mul_mem hb hq hq').1 (σ.V_mul_mem hb hq hq').2 h1 h2

theorem integrable_g (hb : σ.Basic) : Integrable σ.g :=
  (σ.continuous_g hb).integrable_of_hasCompactSupport (σ.hasCompactSupport_g hb)

/-- `I(u) = ∫ g(z) e(uz) dz`. -/
theorem g_fourier (hb : σ.Basic) (u : ℝ) :
    ∫ z, (σ.g z : ℂ) * e (u * z) = σ.Imod u := by
  have hint : ∀ q ∈ σ.Pi, ∀ q' ∈ σ.Pi,
      Integrable fun z => (psi (σ.V q * σ.V q') z : ℂ) * e (u * z) := by
    intro q hq q' hq'
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp (main_continuous_psi (σ.w_pos hb hq hq'))).mul
        (main_continuous_e.comp (continuous_const.mul continuous_id))
    · exact ((hasCompactSupport_psi (σ.w_pos hb hq hq')
        (σ.V_mul_mem hb hq hq').2).comp_left Complex.ofReal_zero).mul_right
  have : ∀ z, (σ.g z : ℂ) * e (u * z) =
      (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi, (psi (σ.V q * σ.V q') z : ℂ) * e (u * z)) /
        (σ.Pi.card : ℂ) ^ 2 := by
    intro z
    simp only [g, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast, Finset.sum_mul, div_mul_eq_mul_div]
  simp_rw [this]
  rw [integral_div, integral_finset_sum _ fun q hq => integrable_finset_sum _ fun q' hq' =>
    hint q hq q' hq', Imod]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [integral_finset_sum _ fun q' hq' => hint q hq q' hq']
  refine Finset.sum_congr rfl fun q' hq' => ?_
  rw [psi_fourier (σ.w_pos hb hq hq') (σ.V_mul_mem hb hq hq').2]
  simp only [mul_assoc]

/-! ### Convolution powers of `g` -/

/-- `cr n` is the density of a sum of `n+1` independent model products. -/
noncomputable def cr : ℕ → ℝ → ℝ
  | 0 => σ.g
  | n + 1 => convolution σ.g (cr n) (ContinuousLinearMap.mul ℝ ℝ) volume

theorem cr_props (hb : σ.Basic) (n : ℕ) :
    Continuous (σ.cr n) ∧ Integrable (σ.cr n) ∧ ∀ z, 0 ≤ σ.cr n z := by
  induction n with
  | zero => exact ⟨σ.continuous_g hb, σ.integrable_g hb, σ.g_nonneg hb⟩
  | succ n ih =>
    refine ⟨?_, ?_, fun z => ?_⟩
    · exact (σ.hasCompactSupport_g hb).continuous_convolution_left _ (σ.continuous_g hb)
        ih.2.1.locallyIntegrable
    · exact (σ.integrable_g hb).integrable_convolution _ ih.2.1
    · show 0 ≤ convolution σ.g (σ.cr n) (ContinuousLinearMap.mul ℝ ℝ) volume z
      rw [convolution_def]
      exact integral_nonneg fun t => mul_nonneg (σ.g_nonneg hb t) (ih.2.2 _)

theorem cr_lower (hb : σ.Basic) (n : ℕ) :
    ∀ z : ℝ, |z - ((n : ℝ) + 1) / 2| ≤ 0.15 - 0.03 * (n : ℝ) → (0.06 : ℝ) ^ n ≤ σ.cr n z := by
  induction n with
  | zero =>
    intro z hz
    simp only [cr, pow_zero]
    rw [abs_le] at hz
    push_cast at hz
    exact σ.one_le_g hb (by linarith) (by linarith)
  | succ n ih =>
    intro z hz
    show _ ≤ convolution σ.g (σ.cr n) (ContinuousLinearMap.mul ℝ ℝ) volume z
    rw [convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    obtain ⟨hc, hi, hnn⟩ := σ.cr_props hb n
    have hint : Integrable fun t => σ.g t * σ.cr n (z - t) :=
      ((σ.continuous_g hb).mul (hc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((σ.hasCompactSupport_g hb).mul_right)
    calc (0.06 : ℝ) ^ (n + 1) = ∫ t in Set.Icc (0.47 : ℝ) 0.53, (0.06 : ℝ) ^ n := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num), pow_succ]
          ring
      _ ≤ ∫ t in Set.Icc (0.47 : ℝ) 0.53, σ.g t * σ.cr n (z - t) := by
          refine setIntegral_mono_on (integrableOn_const (C := (0.06 : ℝ) ^ n) (by simp [Real.volume_Icc]))
            hint.integrableOn measurableSet_Icc fun t ht => ?_
          obtain ⟨ht1, ht2⟩ := ht
          norm_num at ht1 ht2
          have g1 := σ.one_le_g hb (z := t) (by norm_num; linarith) (by norm_num; linarith)
          have c1 : (0.06 : ℝ) ^ n ≤ σ.cr n (z - t) := by
            apply ih
            rw [abs_le] at hz ⊢
            push_cast at hz ⊢
            norm_num at hz ⊢
            constructor <;> linarith [hz.1, hz.2]
          calc (0.06 : ℝ) ^ n = 1 * (0.06 : ℝ) ^ n := (one_mul _).symm
            _ ≤ σ.g t * σ.cr n (z - t) :=
              mul_le_mul g1 c1 (pow_nonneg (by norm_num) n) (σ.g_nonneg hb t)
      _ ≤ ∫ t, σ.g t * σ.cr n (z - t) :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun t =>
            mul_nonneg (σ.g_nonneg hb t) (hnn _))

end Setup
end Young.Filler
