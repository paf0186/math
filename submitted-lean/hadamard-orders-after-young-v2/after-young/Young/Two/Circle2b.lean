/- Source: claude-six-products and codex-young-two, Young/Two/Circle2b.lean. -/
import Young.Two.Circle2a

/-!
# two.tex Section 3: the coefficients of `J2` and of `1_C (U^2 - J2)`
-/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

/-- Fourier coefficient over the window `(c0, c0+1]`. -/
noncomputable def coefW (Φ : ℝ → ℂ) (m : ℕ) : ℂ :=
  ∫ θ in σ.c0..σ.c0 + 1, Φ θ * e (-((m : ℝ) * θ))

/-- Change of variables `θ = a/d + u/N` on an interval about a center. -/
theorem pullback (hb : σ.Basic) (Φ : ℝ → ℂ) (c α β : ℝ) (hαβ : α ≤ β) :
    ∫ θ in Set.Icc (c + α / N σ.h σ.m) (c + β / N σ.h σ.m), Φ θ =
      ((N σ.h σ.m : ℂ))⁻¹ * ∫ u in α..β, Φ (c + u / N σ.h σ.m) := by
  have hN := σ.N_pos' hb
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by
      have : α / N σ.h σ.m ≤ β / N σ.h σ.m := div_le_div_of_nonneg_right hαβ hN.le
      linarith),
    ← intervalIntegral.inv_smul_integral_comp_add_div, Complex.real_smul, Complex.ofReal_inv]

theorem Bθ_eq (p : Σ _ : ℕ, ℕ) : σ.Bθ p =
    Set.Icc (ctr p + (-σ.Tc) / N σ.h σ.m) (ctr p + σ.Tc / N σ.h σ.m) := by
  unfold Bθ; congr 1; ring

theorem Cθ_eq (p : Σ _ : ℕ, ℕ) : σ.Cθ p =
    Set.Icc (ctr p + (-σ.ℓT p) / N σ.h σ.m) (ctr p + σ.ℓT p / N σ.h σ.m) := by
  unfold Cθ; congr 1; ring

theorem gJ_at (hb : σ.Basic) (p : Σ _ : ℕ, ℕ) (u : ℝ) :
    σ.gJ p (ctr p + u / N σ.h σ.m) = (σ.Imod u / (p.1 : ℂ)) ^ 2 := by
  unfold gJ
  have hN := σ.N_pos' hb
  congr 3; field_simp; ring

/-- The coefficient of one term of `J2`. -/
theorem coef_term (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ σ.centersT) (m : ℕ) :
    ∫ θ in σ.c0..σ.c0 + 1, (σ.Bθ p).indicator (σ.gJ p) θ * e (-((m : ℝ) * θ)) =
      ((N σ.h σ.m : ℂ))⁻¹ * (e (-((p.2 : ℝ) * m / p.1)) / (p.1 : ℂ) ^ 2 *
        ∫ u in -σ.Tc..σ.Tc, σ.F2 (m / N σ.h σ.m) u) := by
  have hN := σ.N_pos' hb
  have hcen := (σ.mem_centersT.mp hp).1
  have hsub : σ.Bθ p ⊆ Set.Ioc σ.c0 (σ.c0 + 1) :=
    (σ.Bθ_sub_arc hb p).trans (σ.arc_subset hb hcen)
  have hc : Continuous fun θ => σ.gJ p θ * e (-((m : ℝ) * θ)) := by
    unfold gJ
    exact ((σ.continuous_Imod.comp (by fun_prop)).div_const _ |>.pow 2).mul
      (continuous_e.comp (by fun_prop))
  have e1 : (fun θ => (σ.Bθ p).indicator (σ.gJ p) θ * e (-((m : ℝ) * θ))) =
      (σ.Bθ p).indicator (fun θ => σ.gJ p θ * e (-((m : ℝ) * θ))) := by
    funext θ; by_cases h : θ ∈ σ.Bθ p
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hmeas : MeasurableSet (σ.Bθ p) := by unfold Bθ; exact measurableSet_Icc
  rw [e1, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator hmeas,
    Set.inter_eq_right.mpr hsub, σ.Bθ_eq, σ.pullback hb _ _ _ _ (by linarith [σ.Tc_pos])]
  refine congrArg (fun z : ℂ => (N σ.h σ.m : ℂ)⁻¹ * z) ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro u _
  dsimp only
  rw [σ.gJ_at hb]
  unfold F2
  have hd0 : (p.1 : ℝ) ≠ 0 := by
    have := (mem_centers σ |>.mp hcen).1.1; exact_mod_cast (by omega : p.1 ≠ 0)
  rw [show -((m : ℝ) * (ctr p + u / N σ.h σ.m)) = -((p.2 : ℝ) * m / p.1) + -(m / N σ.h σ.m * u) by
    unfold ctr; field_simp; ring, e_add]
  rw [div_pow]; ring

theorem integrable_indicator_e (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (S : Set ℝ) (hS : MeasurableSet S)
    (m : ℕ) (a : ℝ) :
    IntervalIntegrable (fun θ => S.indicator Φ θ * e (-((m : ℝ) * θ))) volume a (a + 1) := by
  have e1 : (fun θ => S.indicator Φ θ * e (-((m : ℝ) * θ))) =
      S.indicator (fun θ => Φ θ * e (-((m : ℝ) * θ))) := by
    funext θ; by_cases h : θ ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  rw [e1, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  exact (((hΦ.mul (continuous_e.comp (by fun_prop))).integrableOn_Icc).indicator hS).mono_set
    Set.Ioc_subset_Icc_self

theorem continuous_gJ (p : Σ _ : ℕ, ℕ) : Continuous (σ.gJ p) := by
  unfold gJ
  exact ((σ.continuous_Imod.comp (by fun_prop)).div_const _).pow 2

/-- The coefficient of the model: singular series times the truncated singular integral. -/
theorem coef_J2 (hb : σ.Basic) (m : ℕ) :
    σ.coefW σ.J2 m = ((N σ.h σ.m : ℂ))⁻¹ *
      ((∑ d ∈ Icc 1 σ.Tn, ram m d / (d : ℂ) ^ 2) * ∫ u in -σ.Tc..σ.Tc, σ.F2 (m / N σ.h σ.m) u) := by
  have hTQ := σ.Tn_le_Q₀ hb
  unfold coefW J2
  simp_rw [sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun p _ => integrable_indicator_e _
    (σ.continuous_gJ p) _ (by unfold Bθ; exact measurableSet_Icc) m _)]
  rw [sum_congr rfl fun p hp => σ.coef_term hb hp m, ← mul_sum, ← sum_mul]
  congr 2
  -- regroup the centers by denominator
  unfold centersT centers
  rw [sum_filter, sum_sigma]
  have h2 : ∀ d ∈ Icc 1 σ.Q₀, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d),
      (if (⟨d, a⟩ : Σ _ : ℕ, ℕ).1 ≤ σ.Tn then
        e (-((a : ℝ) * m / d)) / (d : ℂ) ^ 2 else 0) =
      if d ≤ σ.Tn then ram m d / (d : ℂ) ^ 2 else 0 := by
    intro d _
    split_ifs with h
    · rw [← sum_div]; rfl
    · simp
  have hset : (Icc 1 σ.Q₀).filter (fun d => d ≤ σ.Tn) = Icc 1 σ.Tn := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hTQ⟩, h2⟩
  rw [sum_congr rfl h2, ← sum_filter, hset, sum_mul]

/-- The real part of the model coefficient. -/
theorem coef_J2_re (hb : σ.Basic) (hi : σ.IDecay) {m : ℕ} (hm1 : N σ.h σ.m ≤ m)
    (hm2 : (m : ℝ) ≤ 1.05 * N σ.h σ.m) :
    1 / 4 * (1 / 4 - 32 / (1 + σ.Tc)) ≤ N σ.h σ.m * (σ.coefW σ.J2 m).re := by
  have hN := σ.N_pos' hb
  have hTn : 1 ≤ σ.Tn := Nat.one_le_two_pow
  rw [σ.coef_J2 hb, show ((N σ.h σ.m : ℂ))⁻¹ = (((N σ.h σ.m)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  have hc1 : 1 ≤ (m : ℝ) / N σ.h σ.m := by rw [le_div_iff₀ hN]; linarith
  have hc2 : (m : ℝ) / N σ.h σ.m ≤ 1.05 := by rw [div_le_iff₀ hN]; linarith
  have hmod := σ.model2 hb hi hc1 hc2 σ.Tc_pos.le
  have hser := sing_series2 m σ.Tn hTn
  have hre : ((∑ d ∈ Icc 1 σ.Tn, ram m d / (d : ℂ) ^ 2) *
      ∫ u in -σ.Tc..σ.Tc, σ.F2 (m / N σ.h σ.m) u).re =
      (∑ d ∈ Icc 1 σ.Tn, (ram m d).re / (d : ℝ) ^ 2) *
        (∫ u in -σ.Tc..σ.Tc, σ.F2 (m / N σ.h σ.m) u).re := by
    have : (∑ d ∈ Icc 1 σ.Tn, ram m d / (d : ℂ) ^ 2) =
        (((∑ d ∈ Icc 1 σ.Tn, (ram m d).re / (d : ℝ) ^ 2) : ℝ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun d _ => ?_
      congr 1
      exact (Complex.ext (by simp) (by simp [ram_im])).symm
    rw [this, Complex.re_ofReal_mul]
  rw [hre]
  have h0 : (0 : ℝ) ≤ 1 / 4 - 32 / (1 + σ.Tc) := by
    have : (2 : ℝ) ^ 325 ≤ σ.Tc := σ.Tc_ge hb
    have : 32 / (1 + σ.Tc) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith only [this])]; linarith only [this]
    linarith
  rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
  exact mul_le_mul hser hmod h0 (by linarith)

theorem pullbackR (hb : σ.Basic) (Φ : ℝ → ℝ) (c α β : ℝ) (hαβ : α ≤ β) :
    ∫ θ in Set.Icc (c + α / N σ.h σ.m) (c + β / N σ.h σ.m), Φ θ =
      (N σ.h σ.m)⁻¹ * ∫ u in α..β, Φ (c + u / N σ.h σ.m) := by
  have hN := σ.N_pos' hb
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by
      have : α / N σ.h σ.m ≤ β / N σ.h σ.m := div_le_div_of_nonneg_right hαβ hN.le
      linarith),
    ← intervalIntegral.inv_smul_integral_comp_add_div, smul_eq_mul]

theorem Cθ_sub_Ioc (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ σ.centersT) :
    σ.Cθ p ⊆ Set.Ioc σ.c0 (σ.c0 + 1) :=
  ((σ.Cθ_sub_Bθ hb hp).trans (σ.Bθ_sub_arc hb p)).trans
    (σ.arc_subset hb (σ.mem_centersT.mp hp).1)

theorem Cθ_disjoint (hb : σ.Basic) :
    Set.Pairwise (↑σ.centersT) (Function.onFun Disjoint σ.Cθ) := by
  intro p hp q hq hpq
  have hp' := (σ.mem_centersT.mp hp).1
  have hq' := (σ.mem_centersT.mp hq).1
  exact (σ.arcs_disjoint hb hp' hq' hpq).mono
    ((σ.Cθ_sub_Bθ hb hp).trans (σ.Bθ_sub_arc hb p))
    ((σ.Cθ_sub_Bθ hb hq).trans (σ.Bθ_sub_arc hb q))

/-- On `Cθ p`, `U^2 - J2 = U^2 - gJ p`. -/
theorem J2_on_C (hb : σ.Basic) {p : Σ _ : ℕ, ℕ} (hp : p ∈ σ.centersT) {θ : ℝ}
    (hθ : θ ∈ σ.Cθ p) : σ.J2 θ = σ.gJ p θ := by
  have hB := σ.Cθ_sub_Bθ hb hp hθ
  rw [σ.J2_on hb (σ.mem_centersT.mp hp).1 (σ.Bθ_sub_arc hb p hB), if_pos hp,
    Set.indicator_of_mem hB]

/-- The `C` part of the coefficient. -/
theorem coef_C (hb : σ.Basic) (m : ℕ) :
    ‖σ.coefW (σ.Cset.indicator fun θ => σ.U θ ^ 2 - σ.J2 θ) m‖ ≤
      (N σ.h σ.m)⁻¹ * ∑ p ∈ σ.centersT, ∫ u in -σ.ℓT p..σ.ℓT p,
        ‖σ.U (ctr p + u / N σ.h σ.m) ^ 2 - (σ.Imod u / (p.1 : ℂ)) ^ 2‖ := by
  have hN := σ.N_pos' hb
  have hmeasC : ∀ p, MeasurableSet (σ.Cθ p) := fun p => by unfold Cθ; exact measurableSet_Icc
  have hCsub : σ.Cset ⊆ Set.Ioc σ.c0 (σ.c0 + 1) :=
    Set.iUnion₂_subset fun p hp => σ.Cθ_sub_Ioc hb hp
  have hCmeas : MeasurableSet σ.Cset := Finset.measurableSet_biUnion _ fun p _ => hmeasC p
  set f : ℝ → ℂ := fun θ => (σ.U θ ^ 2 - σ.J2 θ) * e (-((m : ℝ) * θ))
  have e1 : (fun θ => σ.Cset.indicator (fun θ => σ.U θ ^ 2 - σ.J2 θ) θ * e (-((m : ℝ) * θ))) =
      σ.Cset.indicator f := by
    funext θ; by_cases h : θ ∈ σ.Cset
    · simp [Set.indicator_of_mem h, f]
    · simp [Set.indicator_of_notMem h]
  -- on `Cθ p`, `f` is continuous
  have hcont : ∀ p ∈ σ.centersT, Continuous fun θ =>
      (σ.U θ ^ 2 - σ.gJ p θ) * e (-((m : ℝ) * θ)) := fun p _ =>
    ((σ.continuous_U.pow 2).sub (σ.continuous_gJ p)).mul (continuous_e.comp (by fun_prop))
  have hEq : ∀ p ∈ σ.centersT, Set.EqOn f (fun θ => (σ.U θ ^ 2 - σ.gJ p θ) * e (-((m : ℝ) * θ)))
      (σ.Cθ p) := fun p hp θ hθ => by simp only [f, σ.J2_on_C hb hp hθ]
  have hint : ∀ p ∈ σ.centersT, IntegrableOn f (σ.Cθ p) := fun p hp => by
    have : IntegrableOn (fun θ => (σ.U θ ^ 2 - σ.gJ p θ) * e (-((m : ℝ) * θ))) (σ.Cθ p) := by
      unfold Cθ; exact (hcont p hp).integrableOn_Icc
    exact this.congr_fun (fun θ hθ => (hEq p hp hθ).symm) (hmeasC p)
  unfold coefW
  rw [e1, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator hCmeas,
    Set.inter_eq_right.mpr hCsub]
  rw [show σ.Cset = ⋃ p ∈ σ.centersT, σ.Cθ p from rfl,
    integral_biUnion_finset _ (fun p _ => hmeasC p) (σ.Cθ_disjoint hb) hint]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hℓ0, -⟩ := σ.ℓT_bounds hb hp
  calc ‖∫ θ in σ.Cθ p, f θ‖ ≤ ∫ θ in σ.Cθ p, ‖σ.U θ ^ 2 - σ.gJ p θ‖ := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine setIntegral_congr_fun (hmeasC p) fun θ hθ => ?_
        simp only [f, σ.J2_on_C hb hp hθ, norm_mul, norm_e, mul_one]
    _ = (N σ.h σ.m)⁻¹ * ∫ u in -σ.ℓT p..σ.ℓT p,
          ‖σ.U (ctr p + u / N σ.h σ.m) ^ 2 - (σ.Imod u / (p.1 : ℂ)) ^ 2‖ := by
        rw [σ.Cθ_eq, σ.pullbackR hb (fun θ => ‖σ.U θ ^ 2 - σ.gJ p θ‖) _ _ _ (by linarith)]
        simp only [σ.gJ_at hb]

end Setup
end Young.Filler
