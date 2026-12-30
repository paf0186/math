/- Source: claude-six-products and codex-young-two, Young/Two/Window.lean. -/
import Young.Two.Compare

/-! Missing representations force large coefficients of the remainder. -/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler.Setup

variable (σ : Setup)

theorem measurable_Cset : MeasurableSet σ.Cset :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

theorem int_J2 (a b : ℝ) : IntervalIntegrable σ.J2 volume a b := by
  have ii : ∀ p ∈ σ.centersT, IntervalIntegrable ((σ.Bθ p).indicator (σ.gJ p)) volume a b := by
    intro p _
    rw [intervalIntegrable_iff]
    exact ((σ.continuous_gJ p).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator
      measurableSet_Icc
  unfold J2; simpa only [Finset.sum_fn] using! IntervalIntegrable.sum σ.centersT ii

theorem int_part (s : Set ℝ) (hs : MeasurableSet s) (a b : ℝ) :
    IntervalIntegrable (s.indicator fun θ => σ.U θ ^ 2 - σ.J2 θ) volume a b := by
  have ii := ((σ.continuous_U.pow 2).intervalIntegrable a b).sub (σ.int_J2 a b)
  rw [intervalIntegrable_iff] at ii ⊢
  exact ii.indicator hs

theorem int_Lfun (a b : ℝ) : IntervalIntegrable σ.Lfun volume a b :=
  σ.int_part _ σ.measurable_Cset.compl a b

theorem norm_J2 (hb : σ.Basic) (θ : ℝ) : ‖σ.J2 θ‖ ≤ σ.centersT.card := by
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← mul_one (σ.centersT.card : ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  by_cases h : θ ∈ σ.Bθ p
  · rw [Set.indicator_of_mem h, gJ, norm_pow, norm_div, Complex.norm_natCast]
    have hd : (1 : ℝ) ≤ p.1 := by
      exact_mod_cast (σ.mem_centers.mp (σ.mem_centersT.mp hp).1).1.1
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀
      ((σ.iBound hb _).1.trans hd) (by positivity))
  · simp [Set.indicator_of_notMem h]

theorem int_Lsq (hb : σ.Basic) (a b : ℝ) :
    IntervalIntegrable (fun θ => ‖σ.Lfun θ‖ ^ 2) volume a b := by
  rw [intervalIntegrable_iff]
  have hL := (intervalIntegrable_iff.mp (σ.int_Lfun a b)).aestronglyMeasurable
  have hi : IntegrableOn (fun _ : ℝ => (1 + (σ.centersT.card : ℝ)) ^ 2) (Set.uIoc a b) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine Integrable.mono' hi (hL.norm.pow 2) (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases h : θ ∈ σ.Csetᶜ
  · rw [Lfun, Set.indicator_of_mem h]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (σ.norm_J2 hb θ))
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (σ.norm_U_le hb θ)
  · rw [Lfun, Set.indicator_of_notMem h, norm_zero]; positivity

theorem coef_split (m : ℕ) :
    (∫ θ in (0 : ℝ)..1, σ.U θ ^ 2 * e (-((m : ℝ) * θ))) =
      σ.coefW σ.Lfun m + σ.coefW σ.J2 m +
        σ.coefW (σ.Cset.indicator fun θ => σ.U θ ^ 2 - σ.J2 θ) m := by
  have hp : Function.Periodic (fun θ => σ.U θ ^ 2 * e (-((m : ℝ) * θ))) 1 := by
    intro θ
    dsimp only
    rw [σ.U_periodic θ, show -((m : ℝ) * (θ + 1)) = -(m * θ) + ((-(m : ℤ) : ℤ) : ℝ) by
      push_cast; ring, e_add, e_int, mul_one]
  have h := hp.intervalIntegral_add_eq 0 σ.c0
  rw [zero_add] at h
  rw [h]
  have he : Continuous fun θ => e (-((m : ℝ) * θ)) := continuous_e.comp (by fun_prop)
  have iL := (σ.int_Lfun σ.c0 (σ.c0 + 1)).mul_continuousOn he.continuousOn
  have iJ := (σ.int_J2 σ.c0 (σ.c0 + 1)).mul_continuousOn he.continuousOn
  have iC := (σ.int_part _ σ.measurable_Cset σ.c0 (σ.c0 + 1)).mul_continuousOn he.continuousOn
  unfold coefW
  rw [← intervalIntegral.integral_add iL iJ, ← intervalIntegral.integral_add (iL.add iJ) iC]
  congr 1; funext θ
  rw [σ.U_sq_split θ, add_mul, add_mul]

theorem large_coef (hb : σ.Basic) (hf : σ.FewFillers) (hl : σ.SmallLoss)
    {m : ℕ} (hm1 : N σ.h σ.m ≤ m) (hm2 : (m : ℝ) ≤ 1.05 * N σ.h σ.m)
    (hz : (∫ θ in (0 : ℝ)..1, σ.U θ ^ 2 * e (-((m : ℝ) * θ))) = 0) :
    1 / 40 / N σ.h σ.m ≤ ‖σ.coefW σ.Lfun m‖ := by
  have hn := σ.N_pos' hb
  have hj := σ.coef_J2_re hb (σ.iDecay hb) hm1 hm2
  have ht : 32 / (1 + σ.Tc) ≤ 0.01 := by
    rw [div_le_iff₀ (by linarith [σ.Tc_pos])]
    linarith [σ.Tc_ge hb]
  rw [σ.coef_split] at hz
  have he := congrArg Complex.re hz
  rw [Complex.add_re, Complex.add_re, Complex.zero_re] at he
  have hc := σ.coef_C_bound hb hf hl m
  rw [div_le_iff₀ hn]
  have lo (z : ℂ) := mul_le_mul_of_nonneg_left
    (neg_le_of_abs_le (Complex.abs_re_le_norm z)) hn.le
  linarith only [congrArg (N σ.h σ.m * ·) he, ht, hj, hc, lo (σ.coefW σ.Lfun m),
    lo (σ.coefW (σ.Cset.indicator fun θ => σ.U θ ^ 2 - σ.J2 θ) m)]

theorem bessel_window (hb : σ.Basic) (M : Finset ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ m ∈ M, η ≤ ‖σ.coefW σ.Lfun m‖) :
    (M.card : ℝ) * η ^ 2 ≤ ∫ θ in σ.c0..σ.c0 + 1, ‖σ.Lfun θ‖ ^ 2 := by
  let L := fun θ => σ.Lfun (σ.c0 + θ)
  have iL : IntervalIntegrable L volume 0 1 := by
    simpa [L] using (σ.int_Lfun σ.c0 (σ.c0 + 1)).comp_add_left σ.c0
  have iL2 : IntervalIntegrable (fun θ => ‖L θ‖ ^ 2) volume 0 1 := by
    simpa [L] using (σ.int_Lsq hb σ.c0 (σ.c0 + 1)).comp_add_left σ.c0
  have h : ∀ m ∈ M.image (fun n : ℕ => (n : ℤ)), η ≤ ‖coef L m‖ := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have he : σ.coefW σ.Lfun n = e (-(n * σ.c0)) * coef L n := by
      unfold coefW coef
      rw [← intervalIntegral.integral_const_mul,
        ← add_zero σ.c0, show σ.c0 + 0 + 1 = σ.c0 + 1 by ring,
        ← intervalIntegral.integral_comp_add_left]
      congr 1; funext x
      rw [show -((n : ℝ) * (σ.c0 + x)) = -(n * σ.c0) + -(n * x) by ring, e_add]
      simp only [Int.cast_natCast, L]; ring
    have hh := hM n hn
    rwa [he, norm_mul, norm_e, one_mul] at hh
  have hs := bessel_count L iL iL2 _ h hη
  rw [card_image_of_injective _ Nat.cast_injective] at hs
  simpa only [L, intervalIntegral.integral_comp_add_left (fun x => ‖σ.Lfun x‖ ^ 2),
    add_zero] using hs

end Young.Filler.Setup
