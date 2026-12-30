/- Source: claude-six-products, Young/Three/Arcs.lean. -/
import Young.Filler.AssemblyFinal
import Young.Filler.MainTerm
import Young.Filler.SmallDenFinal
import Young.Filler.Cubic.Box
import Young.Filler.Section1

/-!
# three.tex Section 2 for three products: arcs, the replacement and the off-arc part

`T = 2^τ` with `τ = r/2 - 20`, so `T^2 2^40 ≤ D0` and (4) applies for `d ≤ T`.
On `d(1+|u|) ≤ T` the cube of `U` is replaced by the model `(I(u)/d)^3`.
Away from the arcs, `|U| ≤ X^-.135` and `N ∫|U|^2` is bounded by (5) with `l = 2k`.
-/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler
namespace Setup
variable (σ : Setup)

noncomputable def τ : ℕ := σ.r' / 2 - 20
noncomputable def Tn : ℕ := 2 ^ σ.τ
noncomputable def Tc : ℝ := 2 ^ σ.τ

theorem Tc_eq : σ.Tc = (σ.Tn : ℝ) := by simp [Tc, Tn]

theorem τ_ge (hb : σ.Basic) : 325 ≤ σ.τ := by
  have := hb.r_ge; unfold τ; omega

theorem Tc_pos : 0 < σ.Tc := by unfold Tc; positivity

theorem Tc_ge (hb : σ.Basic) : (2 : ℝ) ^ 325 ≤ σ.Tc := by
  unfold Tc; exact pow_le_pow_right₀ (by norm_num) (σ.τ_ge hb)

theorem P0_ge_two_pow (hb : σ.Basic) : (2 : ℝ) ^ σ.r' ≤ σ.D0 := by
  refine le_trans ?_ hb.b_le_D0
  have := hb.P0_lt_b
  rw [← σ.P0_cast]; exact_mod_cast this.le

theorem Tc_sq (hb : σ.Basic) : σ.Tc ^ 2 * 2 ^ 40 ≤ σ.D0 := by
  refine le_trans ?_ (σ.P0_ge_two_pow hb)
  unfold Tc
  rw [← pow_mul, ← pow_add]
  have := hb.r_ge
  exact pow_le_pow_right₀ (by norm_num) (by unfold τ; omega)

theorem Tn_le_P0 (hb : σ.Basic) : (σ.Tn : ℝ) ≤ P0 σ.h σ.m := by
  rw [σ.P0_cast]; unfold Tn; push_cast
  exact pow_le_pow_right₀ (by norm_num) (by unfold τ; omega)

theorem Tn_le_Q (hb : σ.Basic) : (σ.Tn : ℝ) ≤ Q σ.h σ.m := by
  have ht := σ.atoms_t_pos hb
  have hr : (σ.r' : ℝ) ≤ 64 * (t σ.h σ.m / 1400 + 10) + 1 := by
    have := logb_le_lin ht; linarith [hb.r_hi]
  unfold Q Tn; push_cast
  rw [hb.X_eq, ← rpow_mul (by norm_num), ← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have : (σ.τ : ℝ) ≤ σ.r' / 2 := by
    have : 2 * σ.τ ≤ σ.r' := by unfold τ; omega
    have : (2 * σ.τ : ℕ) ≤ (σ.r' : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  linarith [hb.t_gt]

theorem Tn_le_Q₀ (hb : σ.Basic) : σ.Tn ≤ σ.Q₀ := Nat.le_floor (σ.Tn_le_Q hb)

theorem m_eq3 (h3 : σ.h = 3) : (σ.m : ℝ) = 3 / 2 * N σ.h σ.m := by
  unfold N; rw [h3]; push_cast; ring

/-- The integrand of (2) for three products. -/
noncomputable def f3 (θ : ℝ) : ℂ := σ.U θ ^ 3 * e (-(σ.m * θ))

theorem continuous_f3 : Continuous σ.f3 := by
  unfold f3
  exact (σ.continuous_U.pow 3).mul (continuous_e.comp (by fun_prop))

theorem f3_periodic : Function.Periodic σ.f3 1 := by
  intro θ
  unfold f3
  rw [σ.U_periodic θ, show -((σ.m : ℝ) * (θ + 1)) = -(σ.m * θ) + ((-(σ.m : ℤ) : ℤ) : ℝ) by
    push_cast; ring, e_add, e_int, mul_one]

/-- The integrand on the arc about `a/d`, in the variable `u = N(θ - a/d)`. -/
noncomputable def G3 (a : ℤ) (d : ℕ) (u : ℝ) : ℂ :=
  σ.U (a / d + u / N σ.h σ.m) ^ 3 * e (-(3 / 2 * u))

theorem continuous_G3 (a : ℤ) (d : ℕ) : Continuous (σ.G3 a d) := by
  unfold G3
  exact ((σ.continuous_U.comp (by fun_prop)).pow 3).mul (continuous_e.comp (by fun_prop))

/-- The truncated singular integral for three products. -/
noncomputable def J3 (L : ℝ) : ℂ := ∫ u in -L..L, σ.Imod u ^ 3 * e (-(3 / 2 * u))

theorem arc_integral3 (hb : σ.Basic) (h3 : σ.h = 3) (p : Σ _ : ℕ, ℕ) :
    ∫ θ in σ.arc p, σ.f3 θ =
      ((N σ.h σ.m : ℂ))⁻¹ * (e (-((p.2 : ℝ) * σ.m / p.1)) *
        ∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 (p.2 : ℤ) p.1 u) := by
  have hN : 0 < N σ.h σ.m := by rw [σ.N_eq_Q hb]; exact pow_pos (σ.Q_pos hb) 5
  have hδ := σ.δ_pos hb
  have e1 : (p.2 : ℝ) / p.1 + -(2 * Q σ.h σ.m) / N σ.h σ.m = p.2 / p.1 - σ.δ := by
    unfold δ; ring
  have e2 : (p.2 : ℝ) / p.1 + 2 * Q σ.h σ.m / N σ.h σ.m = p.2 / p.1 + σ.δ := by
    unfold δ; ring
  unfold arc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), ← e1, ← e2,
    ← intervalIntegral.inv_smul_integral_comp_add_div, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext u
  unfold f3 G3
  have hm := σ.m_eq3 h3
  push_cast
  rw [show -((σ.m : ℝ) * ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)) =
      -((p.2 : ℝ) * σ.m / p.1) + -(3 / 2 * u) by
    rw [hm]; field_simp; ring, e_add]
  ring

theorem decomp3 (hb : σ.Basic) :
    ∫ θ in (0 : ℝ)..1, σ.f3 θ =
      (∑ p ∈ centers σ.Q₀, ∫ θ in σ.arc p, σ.f3 θ) +
        ∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f3 θ := by
  have hper := σ.f3_periodic
  have hc : (∫ θ in (0 : ℝ)..1, σ.f3 θ) = ∫ θ in σ.c0..σ.c0 + 1, σ.f3 θ := by
    simpa using hper.intervalIntegral_add_eq 0 σ.c0
  rw [hc, intervalIntegral.integral_of_le (by linarith)]
  have hM : MeasurableSet σ.Marcs :=
    Finset.measurableSet_biUnion _ fun p _ => measurableSet_Icc
  have hsub : σ.Marcs ⊆ Set.Ioc σ.c0 (σ.c0 + 1) :=
    Set.iUnion₂_subset fun p hp => σ.arc_subset hb hp
  rw [← integral_inter_add_sdiff hM
      ((σ.continuous_f3.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self),
    Set.inter_eq_right.mpr hsub]
  congr 1
  exact integral_biUnion_finset _ (fun p _ => measurableSet_Icc) (σ.arcs_disjoint hb)
    (fun p _ => σ.continuous_f3.integrableOn_Icc)

/-- `U = f` for the head with all `2k` primes, so (5) bounds `N ∫ |U|^2`. -/
theorem energy_full (hb : σ.Basic) :
    N σ.h σ.m * ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2 ≤
      162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ (σ.k + σ.k) := by
  have hU : ∀ θ, σ.U θ = σ.fh (σ.k + σ.k) θ := by
    intro θ
    rw [σ.U_avg (l := σ.k + σ.k) (m := 0) (by omega) θ]
    simp [wt]
  have hN : N σ.h σ.m = σ.D0 ^ 2 * (σ.b : ℝ) ^ (σ.k + σ.k) := by
    rw [σ.N_split hb (l := σ.k + σ.k) (m := 0) (by omega), pow_zero, mul_one]
  simp_rw [hU]
  rw [hN]
  exact σ.energy5 hb le_rfl

theorem off_bound3 (hb : σ.Basic) (ho : σ.OffArc) :
    N σ.h σ.m * ‖∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f3 θ‖ ≤
      X σ.h σ.m ^ (-0.135 : ℝ) *
        (162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ (σ.k + σ.k)) := by
  set S := Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs
  have hM : MeasurableSet σ.Marcs :=
    Finset.measurableSet_biUnion _ fun p _ => measurableSet_Icc
  have hS : MeasurableSet S := measurableSet_Ioc.diff hM
  have hX := σ.X_pos hb
  set g : ℝ → ℝ := fun θ => X σ.h σ.m ^ (-0.135 : ℝ) * ‖σ.U θ‖ ^ 2
  have cg : Continuous g := continuous_const.mul (σ.continuous_U.norm.pow 2)
  have pt : ∀ θ ∈ S, ‖σ.f3 θ‖ ≤ g θ := by
    intro θ hθ
    have h := ho θ (σ.offArc_of_not_mem hb hθ.1 hθ.2)
    unfold f3
    rw [norm_mul, norm_e, mul_one, norm_pow]
    have h1 : ‖σ.U θ‖ ≤ X σ.h σ.m ^ (-0.135 : ℝ) := by
      have e : X σ.h σ.m ^ (-0.27 : ℝ) = (X σ.h σ.m ^ (-0.135 : ℝ)) ^ 2 := by
        rw [← rpow_natCast, ← rpow_mul hX.le]; norm_num
      rw [e] at h
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h
    calc ‖σ.U θ‖ ^ 3 = ‖σ.U θ‖ * ‖σ.U θ‖ ^ 2 := by ring
      _ ≤ X σ.h σ.m ^ (-0.135 : ℝ) * ‖σ.U θ‖ ^ 2 := by gcongr
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ => by positivity
  have hN : 0 < N σ.h σ.m := by rw [σ.N_eq_Q hb]; exact pow_pos (σ.Q_pos hb) 5
  have hint : ‖∫ θ in S, σ.f3 θ‖ ≤ X σ.h σ.m ^ (-0.135 : ℝ) * ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2 :=
    calc ‖∫ θ in S, σ.f3 θ‖ ≤ ∫ θ in S, g θ :=
          norm_integral_le_of_norm_le ((cg.integrableOn_Icc (a := σ.c0) (b := σ.c0 + 1)).mono_set
            (Set.diff_subset.trans Set.Ioc_subset_Icc_self))
            (ae_restrict_of_forall_mem hS pt)
      _ ≤ ∫ θ in Set.Ioc σ.c0 (σ.c0 + 1), g θ :=
          setIntegral_mono_set ((cg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
            (Filter.Eventually.of_forall fun θ => hg0 θ)
            (Filter.Eventually.of_forall fun θ hθ => hθ.1)
      _ = ∫ θ in σ.c0..σ.c0 + 1, g θ := (intervalIntegral.integral_of_le (by linarith)).symm
      _ = ∫ θ in (0 : ℝ)..1, g θ := by
          have hp : Function.Periodic g 1 := fun θ => by simp only [g, σ.U_periodic θ]
          simpa using (hp.intervalIntegral_add_eq 0 σ.c0).symm
      _ = X σ.h σ.m ^ (-0.135 : ℝ) * ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
  calc N σ.h σ.m * ‖∫ θ in S, σ.f3 θ‖
      ≤ N σ.h σ.m * (X σ.h σ.m ^ (-0.135 : ℝ) * ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2) := by gcongr
    _ = X σ.h σ.m ^ (-0.135 : ℝ) * (N σ.h σ.m * ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (σ.energy_full hb) (by positivity)

/-- Replacement error on `d(1+|u|) ≤ T`, from (4) and the decay of the model. -/
theorem replace_bound3 (hb : σ.Basic) (hF : σ.F = σ.Ffull) (hi : σ.IDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hg : Int.gcd a d = 1) (u : ℝ) (hu : (d : ℝ) * (1 + |u|) ≤ σ.Tc) :
    ‖σ.G3 a d u - (σ.Imod u / d) ^ 3 * e (-(3 / 2 * u))‖ ≤
      75 * 2 ^ 10 * σ.Tc / (σ.D0 * d ^ 2) * (1 + |u|) ^ (-2 : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hu0 : (0 : ℝ) < 1 + |u| := by positivity
  set R := (d : ℝ) * (1 + |u|) with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [abs_nonneg u]
  have hT2 := σ.Tc_sq hb
  have hD0 : 0 < σ.D0 := σ.atoms_D0_pos hb
  have hdP : (d : ℝ) ≤ P0 σ.h σ.m := by
    have : (d : ℝ) ≤ R := le_mul_of_one_le_right hd0.le (by linarith [abs_nonneg u])
    linarith [σ.Tn_le_P0 hb, σ.Tc_eq]
  set x := σ.U (a / d + u / N σ.h σ.m)
  set y := σ.Imod u / (d : ℂ)
  have hxy : ‖x - y‖ ≤ 2 ^ 10 * R / σ.D0 := σ.smallDenominators_gen hb hF a d u hd hg hdP
  have hy : ‖y‖ ≤ 4 / R := by
    rw [norm_div, Complex.norm_natCast, hR, div_le_div_iff₀ hd0 (by positivity)]
    have := hi u
    rw [le_div_iff₀ hu0] at this
    nlinarith
  have small : 2 ^ 10 * R / σ.D0 ≤ 1 / R := by
    rw [div_le_div_iff₀ hD0 (by linarith)]
    have : R * R ≤ σ.Tc ^ 2 := by nlinarith
    nlinarith
  have hx : ‖x‖ ≤ 5 / R := by
    calc ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
          have := norm_add_le y (x - y); rwa [add_sub_cancel] at this
      _ ≤ 4 / R + 1 / R := by linarith
      _ = 5 / R := by ring
  have hy' : ‖y‖ ≤ 5 / R := hy.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))
  unfold G3
  rw [← sub_mul, norm_mul, norm_e, mul_one]
  calc ‖x ^ 3 - y ^ 3‖ ≤ (3 : ℕ) * (5 / R) ^ (3 - 1) * ‖x - y‖ := norm_pow_sub_pow_le 3 hx hy'
    _ ≤ 3 * (5 / R) ^ 2 * (2 ^ 10 * R / σ.D0) := by
        push_cast; gcongr
    _ = 75 * 2 ^ 10 / (σ.D0 * R) := by field_simp; ring
    _ ≤ 75 * 2 ^ 10 * σ.Tc / (σ.D0 * d ^ 2) * (1 + |u|) ^ (-2 : ℝ) := by
        rw [rpow_neg hu0.le, rpow_two, ← div_eq_mul_inv, div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have e : (d : ℝ) ^ 2 * (1 + |u|) ^ 2 = R * R := by rw [hR]; ring
        have h1 : 0 ≤ 75 * 2 ^ 10 * σ.D0 * R := by positivity
        have h2 := mul_le_mul_of_nonneg_left hu h1
        calc 75 * 2 ^ 10 * (σ.D0 * d ^ 2 * (1 + |u|) ^ 2)
            = 75 * 2 ^ 10 * σ.D0 * R * R := by rw [mul_assoc σ.D0, e]; ring
          _ ≤ 75 * 2 ^ 10 * σ.D0 * R * σ.Tc := h2
          _ = 75 * 2 ^ 10 * σ.Tc * (σ.D0 * R) := by ring

/-- On an arc with `d ≤ T`: the arc integral minus the model is the part with
`|u| > T/d - 1` plus the replacement error. -/
theorem arc_main3 (hb : σ.Basic) (hF : σ.F = σ.Ffull) (hi : σ.IDecay) (a : ℤ) (d : ℕ) (hd : 1 ≤ d)
    (hdT : (d : ℝ) ≤ σ.Tc) (hg : Int.gcd a d = 1) :
    ‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 a d u) - σ.J3 (σ.Tc / d - 1) / (d : ℂ) ^ 3‖ ≤
      ‖(∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 a d u) -
          ∫ u in -(σ.Tc / d - 1)..(σ.Tc / d - 1), σ.G3 a d u‖ +
        2 * (75 * 2 ^ 10 * σ.Tc / (σ.D0 * d ^ 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set ℓ := σ.Tc / d - 1
  have hℓ0 : 0 ≤ ℓ := by
    simp only [ℓ]; rw [sub_nonneg, le_div_iff₀ hd0, one_mul]; exact hdT
  have inR : ∀ u, |u| ≤ ℓ → (d : ℝ) * (1 + |u|) ≤ σ.Tc := by
    intro u hu
    have : 1 + |u| ≤ σ.Tc / d := by simp only [ℓ] at hu; linarith
    rwa [le_div_iff₀ hd0, mul_comm] at this
  set M : ℝ → ℂ := fun u => (σ.Imod u / d) ^ 3 * e (-(3 / 2 * u))
  have cM : Continuous M :=
    ((σ.continuous_Imod.div_const _).pow 3).mul (continuous_e.comp (by fun_prop))
  have rep := tail_bound ((σ.continuous_G3 a d).sub cM) le_rfl hℓ0 (p := 2) (by norm_num)
    (K := 75 * 2 ^ 10 * σ.Tc / (σ.D0 * d ^ 2)) fun u _ hu =>
      σ.replace_bound3 hb hF hi a d hd hg u (inR u hu)
  simp only [neg_zero, intervalIntegral.integral_same, sub_zero, add_zero, one_rpow] at rep
  have model : ∫ u in -ℓ..ℓ, M u = σ.J3 ℓ / (d : ℂ) ^ 3 := by
    unfold J3
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr; intro u _; simp only [M]; rw [div_pow]; ring
  have ii : ∀ f : ℝ → ℂ, Continuous f → ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    fun f hf a b => hf.intervalIntegrable a b
  simp only [Pi.sub_apply] at rep
  rw [intervalIntegral.integral_sub (ii _ (σ.continuous_G3 a d) _ _) (ii _ cM _ _)] at rep
  have eq : (∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 a d u) - σ.J3 ℓ / (d : ℂ) ^ 3 =
      ((∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G3 a d u) - ∫ u in -ℓ..ℓ, σ.G3 a d u) +
      ((∫ u in -ℓ..ℓ, σ.G3 a d u) - ∫ u in -ℓ..ℓ, M u) := by
    rw [model]; ring
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (rep.trans (le_of_eq ?_)))
  norm_num

end Setup
end Young.Filler
