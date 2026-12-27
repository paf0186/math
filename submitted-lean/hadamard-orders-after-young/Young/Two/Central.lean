/- Source: claude-six-products and codex-young-two, Young/Two/Central.lean. -/
import Young.Two.BadBound

/-! The integrals over the central region in two.tex, Section 3. -/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler.Setup

variable (σ : Setup)

theorem centersT_eq (hb : σ.Basic) : σ.centersT = centers σ.Tn := by
  ext p
  simp only [centersT, centers, mem_filter, mem_sigma, mem_Icc]
  have := σ.Tn_le_Q₀ hb
  grind

theorem centersT_sum (hb : σ.Basic) (f : (Σ _ : ℕ, ℕ) → ℝ) (g : ℕ → ℝ)
    (hg : ∀ d ∈ Icc 1 σ.Tn, 0 ≤ g d)
    (h : ∀ p ∈ σ.centersT, f p ≤ g p.1) :
    ∑ p ∈ σ.centersT, f p ≤ ∑ d ∈ Icc 1 σ.Tn, d * g d := by
  refine (sum_le_sum h).trans ?_
  rw [σ.centersT_eq hb, centers, sum_sigma]
  refine sum_le_sum fun d hd => ?_
  simp only
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_filter_le _ _).trans (card_range d).le)) (hg d hd)

theorem centersT_card (hb : σ.Basic) : (σ.centersT.card : ℝ) ≤ σ.Tc ^ 2 := by
  have h := σ.centersT_sum hb (fun _ => 1) (fun _ => 1) (by intros; norm_num)
    (fun _ _ => le_rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans ((sum_le_sum (g := fun _ => (σ.Tn : ℝ)) fun d hd =>
    Nat.cast_le.mpr (mem_Icc.mp hd).2).trans ?_)
  simp [σ.Tc_eq, sq]

noncomputable def central (f : (Σ _ : ℕ, ℕ) → ℝ → ℝ) : ℝ :=
  ∑ p ∈ σ.centersT, ∫ u in -σ.ℓT p..σ.ℓT p, f p u

theorem central_const (hb : σ.Basic) {c : ℝ} (hc : 0 ≤ c) :
    σ.central (fun _ _ => c) ≤ 2 * σ.Tc ^ 2 * c := by
  have ht := σ.Tc_pos
  refine (σ.centersT_sum hb _ (fun d => 2 * σ.Tc / d * c)
    (fun _ _ => by positivity) (fun p hp => ?_)).trans ?_
  · have hd : (0 : ℝ) < p.1 := by
      exact_mod_cast (σ.mem_centers.mp (σ.mem_centersT.mp hp).1).1.1
    rw [intervalIntegral.integral_const, smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hc
    unfold ℓT
    linarith [show 2 * σ.Tc / p.1 = 2 * (σ.Tc / p.1) by ring]
  · have e : ∀ d ∈ Icc 1 σ.Tn, (d : ℝ) * (2 * σ.Tc / d * c) = 2 * σ.Tc * c := by
      intro d hd
      have : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      field_simp
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
    simp [σ.Tc_eq]; ring_nf; exact le_rfl

theorem central_model (hb : σ.Basic) :
    σ.central (fun p u => ‖σ.Imod u / (p.1 : ℂ)‖ ^ 2) ≤ 5 * σ.r' := by
  refine (σ.centersT_sum hb _ (fun d => (25 / 2) / (d : ℝ) ^ 2)
    (fun _ _ => by positivity) (fun p hp => ?_)).trans ?_
  · simp_rw [norm_div, Complex.norm_natCast, div_pow]
    rw [intervalIntegral.integral_div]
    exact div_le_div_of_nonneg_right (σ.integral_I_sq hb _ (σ.ℓT_bounds hb hp).1) (by positivity)
  · have e : ∀ d ∈ Icc 1 σ.Tn, (d : ℝ) * (25 / 2 / (d : ℝ) ^ 2) = 25 / 2 * (1 / d) := by
      intro d hd
      have : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      field_simp
    rw [sum_congr rfl e, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Young.Two.harm_le _) (by norm_num :
      (0 : ℝ) ≤ 25 / 2)).trans ?_
    rw [← σ.Tc_eq, Tc, Real.log_pow]
    have hτ : 2 * (σ.τ : ℝ) ≤ σ.r' := by
      exact_mod_cast (show 2 * σ.τ ≤ σ.r' by unfold τ; omega)
    have hr : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) σ.τ)]

noncomputable def θp (p : Σ _ : ℕ, ℕ) (u : ℝ) : ℝ := ctr p + u / N σ.h σ.m

theorem continuous_θp (p : Σ _ : ℕ, ℕ) : Continuous (σ.θp p) := by unfold θp; fun_prop

theorem central_bad (hb : σ.Basic) (hf : σ.FewFillers) :
    σ.central (fun p u => ‖σ.discarded (σ.θp p u)‖ ^ 2) ≤ 16000 / (σ.r' : ℝ) ^ 4 := by
  refine le_trans ?_ (σ.bad_rectangle hb hf)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h0,h1⟩ := σ.ℓT_bounds hb hp
  have hc := (σ.continuous_discarded.comp (σ.continuous_θp p)).norm.pow 2
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_mono_set (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun _ => by positivity)
    (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc (neg_le_neg h1) h1))

end Young.Filler.Setup
