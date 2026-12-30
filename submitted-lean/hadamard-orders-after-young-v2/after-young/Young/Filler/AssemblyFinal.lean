/- Source: claude-six-products, Young/Six/AssemblyFinal.lean. -/
import Young.Filler.AssemblyMain

/-!
# Assembly, part three: from the six estimates of Section 2 to `CirclePos`
-/

open Real Finset MeasureTheory Filter Topology

set_option exponentiation.threshold 2000
set_option maxRecDepth 8192

namespace Young.Filler
namespace Setup
variable (σ : Setup)

/-- The integrand of (2) for six products. -/
noncomputable def f6 (θ : ℝ) : ℂ := σ.U θ ^ 6 * e (-(σ.m * θ))

theorem continuous_f6 : Continuous σ.f6 := by
  unfold f6
  exact (σ.continuous_U.pow 6).mul (continuous_e.comp (by fun_prop))

theorem f6_periodic : Function.Periodic σ.f6 1 := by
  intro θ
  unfold f6
  rw [σ.U_periodic θ, show -((σ.m : ℝ) * (θ + 1)) = -(σ.m * θ) + ((-(σ.m : ℤ) : ℤ) : ℝ) by
    push_cast; ring, e_add, e_int, mul_one]

theorem m_eq (h6 : σ.h = 6) : (σ.m : ℝ) = 3 * N σ.h σ.m := by
  unfold N; rw [h6]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- The arc integral in the variable `u`. -/
theorem arc_integral (hb : σ.Basic) (h6 : σ.h = 6) (p : Σ _ : ℕ, ℕ) :
    ∫ θ in σ.arc p, σ.f6 θ =
      ((N σ.h σ.m : ℂ))⁻¹ * (e (-((p.2 : ℝ) * σ.m / p.1)) *
        ∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G (p.2 : ℤ) p.1 u) := by
  have hN : 0 < N σ.h σ.m := by rw [σ.N_eq_Q hb]; exact pow_pos (σ.Q_pos hb) 5
  have hδ := σ.δ_pos hb
  have e1 : (p.2 : ℝ) / p.1 + -(2 * Q σ.h σ.m) / N σ.h σ.m = p.2 / p.1 - σ.δ := by
    unfold δ; ring
  have e2 : (p.2 : ℝ) / p.1 + 2 * Q σ.h σ.m / N σ.h σ.m = p.2 / p.1 + σ.δ := by
    unfold δ; ring
  unfold arc
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), ← e1, ← e2,
    ← intervalIntegral.inv_smul_integral_comp_add_div, Complex.real_smul, Complex.ofReal_inv]
  refine congrArg (fun z : Complex => _ * z) ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  unfold f6 G
  have hm := σ.m_eq h6
  push_cast
  rw [show -((σ.m : ℝ) * ((p.2 : ℝ) / p.1 + u / N σ.h σ.m)) =
      -((p.2 : ℝ) * σ.m / p.1) + -(3 * u) by
    rw [hm]; field_simp; ring, e_add]
  ring


theorem decomp (hb : σ.Basic) :
    ∫ θ in (0 : ℝ)..1, σ.f6 θ =
      (∑ p ∈ centers σ.Q₀, ∫ θ in σ.arc p, σ.f6 θ) +
        ∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f6 θ := by
  have hper := σ.f6_periodic
  have hc : (∫ θ in (0 : ℝ)..1, σ.f6 θ) = ∫ θ in σ.c0..σ.c0 + 1, σ.f6 θ := by
    simpa using hper.intervalIntegral_add_eq 0 σ.c0
  rw [hc, intervalIntegral.integral_of_le (by linarith)]
  have hM : MeasurableSet σ.Marcs :=
    Finset.measurableSet_biUnion _ fun p _ => measurableSet_Icc
  have hsub : σ.Marcs ⊆ Set.Ioc σ.c0 (σ.c0 + 1) :=
    Set.iUnion₂_subset fun p hp => σ.arc_subset hb hp
  rw [← integral_inter_add_sdiff hM
      ((σ.continuous_f6.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self),
    Set.inter_eq_right.mpr hsub]
  congr 1
  exact integral_biUnion_finset _ (fun p _ => measurableSet_Icc) (σ.arcs_disjoint hb)
    (fun p _ => σ.continuous_f6.integrableOn_Icc)

/-- Energy bound in the form used below. -/
noncomputable def EB : ℝ := X σ.h σ.m ^ (-3.8 : ℝ) * (2 * X σ.h σ.m ^ 2 * (1 + Real.log (X σ.h σ.m)))

theorem off_bound (hb : σ.Basic) (ho : σ.OffArc) (he : σ.Energy) :
    ‖∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f6 θ‖ ≤ X σ.h σ.m ^ (-0.54 : ℝ) * σ.EB := by
  set S := Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs
  have hM : MeasurableSet σ.Marcs :=
    Finset.measurableSet_biUnion _ fun p _ => measurableSet_Icc
  have hS : MeasurableSet S := measurableSet_Ioc.diff hM
  set g : ℝ → ℝ := fun θ => X σ.h σ.m ^ (-0.54 : ℝ) * ‖σ.U θ‖ ^ 2
  have cg : Continuous g := continuous_const.mul (σ.continuous_U.norm.pow 2)
  have hX := σ.X_pos hb
  have pt : ∀ θ ∈ S, ‖σ.f6 θ‖ ≤ g θ := by
    intro θ hθ
    have h := ho θ (σ.offArc_of_not_mem hb hθ.1 hθ.2)
    unfold f6
    rw [norm_mul, norm_e, mul_one, norm_pow]
    have h2 : (‖σ.U θ‖ ^ 2) ^ 2 ≤ (X σ.h σ.m ^ (-0.27 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    have e54 : (X σ.h σ.m ^ (-0.27 : ℝ)) ^ 2 = X σ.h σ.m ^ (-0.54 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hX.le]; norm_num
    rw [e54] at h2
    calc ‖σ.U θ‖ ^ 6 = (‖σ.U θ‖ ^ 2) ^ 2 * ‖σ.U θ‖ ^ 2 := by ring
      _ ≤ X σ.h σ.m ^ (-0.54 : ℝ) * ‖σ.U θ‖ ^ 2 := by gcongr
  have hg0 : ∀ θ, 0 ≤ g θ := fun θ => by positivity
  calc ‖∫ θ in S, σ.f6 θ‖ ≤ ∫ θ in S, g θ :=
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
    _ = X σ.h σ.m ^ (-0.54 : ℝ) * ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ X σ.h σ.m ^ (-0.54 : ℝ) * σ.EB := by
        gcongr
        exact he


/-- The integrand of the singular integral. -/
noncomputable def F6 (u : ℝ) : ℂ := σ.Imod u ^ 6 * e (-(3 * u))

theorem continuous_F6 : Continuous σ.F6 := by
  unfold F6; exact (σ.continuous_Imod.pow 6).mul (continuous_e.comp (by fun_prop))

theorem F6_bound (hi : σ.IDecay) (u : ℝ) : ‖σ.F6 u‖ ≤ 4 ^ 6 * (1 + |u|) ^ (-(6 : ℝ)) := by
  unfold F6
  rw [norm_mul, norm_e, mul_one, norm_pow, rpow_neg (by positivity),
    show ((6 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hi u) 6

theorem mainTerm6 (h6 : σ.h = 6) (hm : σ.MainTerm) : (2 : ℝ) ^ (-21 : ℤ) ≤ (∫ u, σ.F6 u).re := by
  have := hm
  unfold MainTerm at this
  rw [h6] at this
  convert this using 4
  unfold F6
  congr 3; norm_num

theorem integrable_F6 (h6 : σ.h = 6) (hm : σ.MainTerm) : Integrable σ.F6 := by
  by_contra hne
  have := σ.mainTerm6 h6 hm
  rw [integral_undef hne, Complex.zero_re] at this
  exact absurd this (not_le.mpr (by positivity))

theorem J_tail (h6 : σ.h = 6) (hi : σ.IDecay) (hm : σ.MainTerm) {ℓ' : ℝ} (hℓ : 0 ≤ ℓ') :
    ‖(∫ u, σ.F6 u) - σ.J ℓ'‖ ≤ 2 * 4 ^ 6 * ((1 + ℓ') ^ (1 - 6 : ℝ) / (6 - 1)) := by
  have tend := intervalIntegral_tendsto_integral (σ.integrable_F6 h6 hm)
    tendsto_neg_atTop_atBot tendsto_id
  refine le_of_tendsto ((tend.sub_const (σ.J ℓ')).norm) ?_
  filter_upwards [eventually_ge_atTop ℓ'] with L hL
  have := tail_bound σ.continuous_F6 hℓ hL (p := 6) (K := 4 ^ 6) (by norm_num)
    fun u _ _ => σ.F6_bound hi u
  simpa [J, F6, id] using this


theorem sing_series (m T₀ : ℕ) (hT : 1 ≤ T₀) :
    3 / 4 ≤ ∑ d ∈ Icc 1 T₀, (ram m d).re / (d : ℝ) ^ 6 := by
  rw [Finset.Icc_eq_cons_Ioc hT, sum_cons, ram_one]
  simp only [Complex.one_re, Nat.cast_one, one_pow, div_one]
  have tail : ∑ d ∈ Ioc 1 T₀, (d : ℝ) ^ (-(5 : ℝ)) ≤ 1 / 4 := by
    have := sum_rpow_tail (T₀ := 1) (Q₀ := T₀) (p := 5) le_rfl (by norm_num)
    norm_num at this ⊢; linarith
  have : -(1 / 4 : ℝ) ≤ ∑ d ∈ Ioc 1 T₀, (ram m d).re / (d : ℝ) ^ 6 := by
    rw [← neg_le_neg_iff, neg_neg, ← sum_neg_distrib]
    refine le_trans (sum_le_sum fun d hd => ?_) tail
    have hd : (0 : ℝ) < d := by
      have := (Finset.mem_Ioc.mp hd).1; exact_mod_cast (by omega : 0 < d)
    have h1 : |(ram m d).re| ≤ d := (Complex.abs_re_le_norm _).trans (norm_ram_le m d)
    have e5 : (d : ℝ) ^ (-(5 : ℝ)) = d / d ^ 6 := by
      rw [rpow_neg hd.le, show ((5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
      field_simp
    rw [e5, neg_le, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [neg_abs_le (ram m d).re]) (by positivity)
  linarith

theorem rp_id {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * x ^ (-2.34 : ℝ) * (y / x) ^ (-1.34 : ℝ) = y ^ (-1.34 : ℝ) := by
  have h1 : x * x ^ (-2.34 : ℝ) = x ^ (1 + -2.34 : ℝ) := by rw [rpow_add hx, rpow_one]
  rw [div_rpow hy.le hx.le, h1, mul_div_assoc', div_eq_iff (rpow_pos_of_pos hx _).ne',
    mul_comm (y ^ _)]
  congr 1; norm_num

theorem rp_id' {x : ℝ} (hx : 0 < x) : x * x ^ (-2.34 : ℝ) = x ^ (-1.34 : ℝ) := by
  rw [show x * x ^ (-2.34 : ℝ) = x ^ (1 + -2.34 : ℝ) by rw [rpow_add hx, rpow_one]]; norm_num


/-- The model term on the arc at `d`. -/
noncomputable def mainD (d : ℕ) : ℂ := if d ≤ 2 ^ 330 then σ.J (ℓ d) / (d : ℂ) ^ 6 else 0

/-- Arc integral of `G` at the center `p`. -/
noncomputable def Gint (p : Σ _ : ℕ, ℕ) : ℂ :=
  ∫ u in -(2 * Q σ.h σ.m)..(2 * Q σ.h σ.m), σ.G (p.2 : ℤ) p.1 u

noncomputable def T' : ℝ := (2 : ℝ) ^ 330

/-- Error bound per center, already divided by `d`. -/
noncomputable def Bd (d : ℕ) : ℝ :=
  if d ≤ 2 ^ 330 then (2 ^ 73 / 1.34 * T' ^ (-1.34 : ℝ) + 2 ^ 24 / σ.D0) / d
  else 2 ^ 73 / 1.34 * (d : ℝ) ^ (-1.34 : ℝ) / d

theorem arc_err (hb : σ.Basic) (hd3 : σ.ArcDecay) (hsd : σ.SmallDenominators) (hi : σ.IDecay)
    {p : Σ _ : ℕ, ℕ} (hp : p ∈ centers σ.Q₀) : ‖σ.Gint p - σ.mainD p.1‖ ≤ σ.Bd p.1 := by
  rw [mem_centers] at hp
  obtain ⟨⟨hd1, hdQ⟩, -, hco⟩ := hp
  have hd : (0 : ℝ) < p.1 := by exact_mod_cast hd1
  have hg : Int.gcd (p.2 : ℤ) p.1 = 1 := by simpa [Int.gcd] using hco
  have hD := σ.D0_ge hb
  have hD0 : 0 < σ.D0 := lt_of_lt_of_le (by positivity) hD
  have hT0 : (0 : ℝ) < T' := by unfold T'; positivity
  unfold mainD Bd Gint
  split_ifs with hT
  · have hT' : (p.1 : ℝ) ≤ 2 ^ 330 := by exact_mod_cast hT
    have h := σ.arc_main hb hd3 hsd hi (p.2 : ℤ) p.1 hd1 hT' hg
    have e1 : 1 + ℓ p.1 = T' / p.1 := by unfold ℓ T'; ring
    have key : (p.1 : ℝ) ^ (-2.34 : ℝ) * (T' / p.1) ^ (-1.34 : ℝ) = T' ^ (-1.34 : ℝ) / p.1 := by
      rw [← rp_id hd hT0, eq_div_iff hd.ne']; ring
    have h4 : 4 * 5 ^ 5 * 2 ^ 10 / (σ.D0 * (p.1 : ℝ) ^ 4) ≤ 2 ^ 24 / σ.D0 / p.1 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℝ) ≤ p.1 := by exact_mod_cast hd1
      have h3 : (p.1 : ℝ) ≤ p.1 ^ 4 := by
        calc (p.1 : ℝ) = p.1 ^ 1 := (pow_one _).symm
          _ ≤ p.1 ^ 4 := pow_le_pow_right₀ this (by norm_num)
      have : 0 < σ.D0 * (p.1 : ℝ) := by positivity
      nlinarith
    calc _ ≤ _ := h
      _ = 2 ^ 73 / 1.34 * ((p.1 : ℝ) ^ (-2.34 : ℝ) * (T' / p.1) ^ (-1.34 : ℝ)) +
            4 * 5 ^ 5 * 2 ^ 10 / (σ.D0 * (p.1 : ℝ) ^ 4) := by
          rw [e1]; norm_num; ring
      _ ≤ 2 ^ 73 / 1.34 * (T' ^ (-1.34 : ℝ) / p.1) + 2 ^ 24 / σ.D0 / p.1 := by
          rw [key]; gcongr
      _ = _ := by ring
  · have hdQ' : (p.1 : ℝ) ≤ Q σ.h σ.m := (show (p.1 : ℝ) ≤ σ.Q₀ by exact_mod_cast hdQ).trans
      (σ.Q₀_le hb)
    have h := σ.arc_tail hb hd3 (p.2 : ℤ) p.1 hd1 hdQ' hg
    have key2 : (p.1 : ℝ) ^ (-2.34 : ℝ) = (p.1 : ℝ) ^ (-1.34 : ℝ) / p.1 := by
      rw [← rp_id' hd, eq_div_iff hd.ne']; ring
    rw [sub_zero]
    refine h.trans (le_of_eq ?_)
    rw [key2]; ring

theorem err_sum (hb : σ.Basic) (hd3 : σ.ArcDecay) (hsd : σ.SmallDenominators) (hi : σ.IDecay) :
    ∑ p ∈ centers σ.Q₀, ‖σ.Gint p - σ.mainD p.1‖ ≤
      T' * (2 ^ 73 / 1.34 * T' ^ (-1.34 : ℝ) + 2 ^ 24 / σ.D0) +
        2 ^ 73 / 1.34 * (((2 ^ 330 : ℕ) : ℝ) ^ (1 - 1.34 : ℝ) / (1.34 - 1)) := by
  have hD0 : 0 < σ.D0 := lt_of_lt_of_le (by positivity) (σ.D0_ge hb)
  calc ∑ p ∈ centers σ.Q₀, ‖σ.Gint p - σ.mainD p.1‖ ≤ ∑ p ∈ centers σ.Q₀, σ.Bd p.1 :=
        sum_le_sum fun p hp => σ.arc_err hb hd3 hsd hi hp
    _ = ∑ d ∈ Icc 1 σ.Q₀, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d), σ.Bd d := by
        unfold centers; rw [sum_sigma]
    _ ≤ ∑ d ∈ Icc 1 σ.Q₀, (d : ℝ) * σ.Bd d := by
        refine sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hB : 0 ≤ σ.Bd d := by
          unfold Bd T'; split_ifs <;> positivity
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_filter_le _ _).trans (card_range d).le
    _ = ∑ d ∈ (Icc 1 σ.Q₀).filter (· ≤ 2 ^ 330), (d : ℝ) * σ.Bd d +
          ∑ d ∈ (Icc 1 σ.Q₀).filter (fun d => ¬ d ≤ 2 ^ 330), (d : ℝ) * σ.Bd d :=
        (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ T' * (2 ^ 73 / 1.34 * T' ^ (-1.34 : ℝ) + 2 ^ 24 / σ.D0) +
          2 ^ 73 / 1.34 * (((2 ^ 330 : ℕ) : ℝ) ^ (1 - 1.34 : ℝ) / (1.34 - 1)) := by
        refine add_le_add ?_ ?_
        · have : ∀ d ∈ (Icc 1 σ.Q₀).filter (· ≤ 2 ^ 330), (d : ℝ) * σ.Bd d =
              2 ^ 73 / 1.34 * T' ^ (-1.34 : ℝ) + 2 ^ 24 / σ.D0 := by
            intro d hd
            rw [Finset.mem_filter, Finset.mem_Icc] at hd
            have : (0 : ℝ) < d := by exact_mod_cast hd.1.1
            unfold Bd; rw [if_pos hd.2]; field_simp
          rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by unfold T'; positivity)
          have : ((Icc 1 σ.Q₀).filter (· ≤ 2 ^ 330)).card ≤ 2 ^ 330 := by
            calc _ ≤ (Icc 1 (2 ^ 330)).card := card_le_card fun d hd => by
                  rw [Finset.mem_filter, Finset.mem_Icc] at hd
                  exact Finset.mem_Icc.mpr ⟨hd.1.1, hd.2⟩
              _ = 2 ^ 330 := by simp
          unfold T'; exact_mod_cast this
        · calc _ = ∑ d ∈ (Icc 1 σ.Q₀).filter (fun d => ¬ d ≤ 2 ^ 330),
                2 ^ 73 / 1.34 * (d : ℝ) ^ (-1.34 : ℝ) := by
                refine sum_congr rfl fun d hd => ?_
                rw [Finset.mem_filter, Finset.mem_Icc] at hd
                have : (0 : ℝ) < d := by exact_mod_cast hd.1.1
                unfold Bd; rw [if_neg hd.2]; field_simp
            _ ≤ ∑ d ∈ Ioc (2 ^ 330) σ.Q₀, 2 ^ 73 / 1.34 * (d : ℝ) ^ (-1.34 : ℝ) := by
                refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
                rw [Finset.mem_filter, Finset.mem_Icc] at hd
                exact Finset.mem_Ioc.mpr ⟨by omega, hd.1.2⟩
            _ = 2 ^ 73 / 1.34 * ∑ d ∈ Ioc (2 ^ 330) σ.Q₀, (d : ℝ) ^ (-1.34 : ℝ) := by
                rw [mul_sum]
            _ ≤ _ := by
                gcongr
                exact sum_rpow_tail Nat.one_le_two_pow (by norm_num)


theorem main_sum (hb : σ.Basic) (h6 : σ.h = 6) (hi : σ.IDecay) (hm : σ.MainTerm) :
    3 / 4 * (2 : ℝ) ^ (-21 : ℤ) - (2 ^ 330 : ℕ) * ((2 * 4 ^ 6 / 5) / T' ^ 5) ≤
      (∑ d ∈ Icc 1 (2 ^ 330), ram σ.m d * (σ.J (ℓ d) / (d : ℂ) ^ 6)).re := by
  set Ji := ∫ u, σ.F6 u
  have hJ := σ.mainTerm6 h6 hm
  have hT : (0 : ℝ) < T' := by unfold T'; positivity
  have term : ∀ d ∈ Icc 1 (2 ^ 330),
      (ram σ.m d).re / (d : ℝ) ^ 6 * Ji.re - (2 * 4 ^ 6 / 5) / T' ^ 5 ≤
        (ram σ.m d * (σ.J (ℓ d) / (d : ℂ) ^ 6)).re := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hdT : (d : ℝ) ≤ 2 ^ 330 := by exact_mod_cast hd.2
    have hℓ : 0 ≤ ℓ d := by
      unfold ℓ; rw [sub_nonneg, le_div_iff₀ hd0, one_mul]; exact hdT
    have tl := σ.J_tail h6 hi hm hℓ
    have e1 : 1 + ℓ d = T' / d := by unfold ℓ T'; ring
    rw [e1, show (1 - 6 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity),
      rpow_natCast, div_pow] at tl
    have eq : (ram σ.m d * (σ.J (ℓ d) / (d : ℂ) ^ 6)).re =
        (ram σ.m d).re / (d : ℝ) ^ 6 * (σ.J (ℓ d)).re := by
      rw [Complex.mul_re, ram_im, zero_mul, sub_zero,
        show ((d : ℂ) ^ 6) = (((d : ℝ) ^ 6 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
      ring
    rw [eq]
    have hre : |Ji.re - (σ.J (ℓ d)).re| ≤ 2 * 4 ^ 6 * (((T' ^ 5 / d ^ 5)⁻¹) / (6 - 1)) := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans tl
    have hr : |(ram σ.m d).re| ≤ d := (Complex.abs_re_le_norm _).trans (norm_ram_le _ _)
    have key : |(ram σ.m d).re / (d : ℝ) ^ 6 * (Ji.re - (σ.J (ℓ d)).re)| ≤
        (2 * 4 ^ 6 / 5) / T' ^ 5 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 6)]
      calc |(ram σ.m d).re| / (d : ℝ) ^ 6 * |Ji.re - (σ.J (ℓ d)).re| ≤
            d / (d : ℝ) ^ 6 * (2 * 4 ^ 6 * (((T' ^ 5 / d ^ 5)⁻¹) / (6 - 1))) := by gcongr
        _ = (2 * 4 ^ 6 / 5) / T' ^ 5 := by field_simp; ring
    have h5 := (le_abs_self _).trans key
    rw [mul_sub] at h5
    linarith
  calc 3 / 4 * (2 : ℝ) ^ (-21 : ℤ) - (2 ^ 330 : ℕ) * ((2 * 4 ^ 6 / 5) / T' ^ 5)
      ≤ (∑ d ∈ Icc 1 (2 ^ 330), (ram σ.m d).re / (d : ℝ) ^ 6) * Ji.re -
          (2 ^ 330 : ℕ) * ((2 * 4 ^ 6 / 5) / T' ^ 5) := by
        have hS := sing_series σ.m (2 ^ 330) Nat.one_le_two_pow
        exact sub_le_sub_right (mul_le_mul hS hJ (by positivity) (by linarith)) _
    _ = ∑ d ∈ Icc 1 (2 ^ 330), ((ram σ.m d).re / (d : ℝ) ^ 6 * Ji.re - (2 * 4 ^ 6 / 5) / T' ^ 5) := by
        rw [sum_sub_distrib, sum_mul, sum_const, nsmul_eq_mul]; simp
    _ ≤ _ := by
        rw [Complex.re_sum]
        exact sum_le_sum term

private theorem error_bound_pos {a b c d b' c' d' : Real}
    (hb : b <= b') (hc : c <= c') (hd : d <= d')
    (h : 0 < a - (b' + c') - d') : 0 < a - (b + c) - d :=
  lt_of_lt_of_le h (sub_le_sub (sub_le_sub_left (add_le_add hb hc) _) hd)

private theorem sum_pos_of_error_bound {a b c x y z : Real}
    (hx : a <= x) (hy : -b <= y) (hz : -c <= z)
    (h : 0 < a - b - c) : 0 < x + y + z := by
  linarith

theorem final_numbers (hb : σ.Basic) :
    0 < 3 / 4 * (2 : ℝ) ^ (-21 : ℤ) - (2 ^ 330 : ℕ) * ((2 * 4 ^ 6 / 5) / T' ^ 5) -
      (T' * (2 ^ 73 / 1.34 * T' ^ (-1.34 : ℝ) + 2 ^ 24 / σ.D0) +
        2 ^ 73 / 1.34 * (((2 ^ 330 : ℕ) : ℝ) ^ (1 - 1.34 : ℝ) / (1.34 - 1))) -
      N σ.h σ.m * (X σ.h σ.m ^ (-0.54 : ℝ) * σ.EB) := by
  have hX := σ.X_pos hb
  have hXg := σ.X_ge hb
  have hD := σ.D0_ge hb
  have hD0 : 0 < σ.D0 := lt_of_lt_of_le (by positivity) hD
  have hT : T' = (2 : ℝ) ^ (330 : ℝ) := by unfold T'; norm_cast
  -- powers of T
  have h112 : (2 : ℝ) ^ (-112 : ℝ) = 1 / 2 ^ 112 := by
    rw [rpow_neg (by norm_num), show (112 : ℝ) = ((112 : ℕ) : ℝ) by norm_num, rpow_natCast]; ring
  have t1 : T' * T' ^ (-1.34 : ℝ) ≤ 1 / 2 ^ 112 := by
    have e : T' * T' ^ (-1.34 : ℝ) = (2 : ℝ) ^ (330 + 330 * -1.34 : ℝ) := by
      rw [rpow_add (by norm_num), rpow_mul (by norm_num), ← hT]
    rw [e, ← h112]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hcast : ((2 ^ 330 : ℕ) : ℝ) = T' := by unfold T'; rw [Nat.cast_pow, Nat.cast_ofNat]
  have t2 : ((2 ^ 330 : ℕ) : ℝ) ^ (1 - 1.34 : ℝ) ≤ 1 / 2 ^ 112 := by
    rw [hcast, hT, ← rpow_mul (by norm_num), ← h112]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have t3 : T' * (2 ^ 24 / σ.D0) ≤ 2 ^ 354 / 2 ^ 690 := by
    unfold T'
    rw [← mul_div_assoc, ← pow_add]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD
  have t4 : ((2 ^ 330 : ℕ) : ℝ) * ((2 * 4 ^ 6 / 5) / T' ^ 5) = (2 * 4 ^ 6 / 5) / 2 ^ 1320 := by
    unfold T'; push_cast; rw [← pow_mul]; field_simp; ring
  -- the energy term
  have t5 : N σ.h σ.m * (X σ.h σ.m ^ (-0.54 : ℝ) * σ.EB) ≤ 22 / 2 ^ 456 := by
    have hlog : Real.log (X σ.h σ.m) ≤ X σ.h σ.m ^ (0.1 : ℝ) / 0.1 :=
      log_le_rpow_div hX.le (by norm_num)
    have h1 : 1 ≤ X σ.h σ.m ^ (0.1 : ℝ) := one_le_rpow (le_trans (by norm_num) hXg) (by norm_num)
    have eq : N σ.h σ.m * (X σ.h σ.m ^ (-0.54 : ℝ) * σ.EB) =
        2 * X σ.h σ.m ^ (-0.34 : ℝ) * (1 + Real.log (X σ.h σ.m)) := by
      unfold EB; rw [hb.N_eq]
      have : X σ.h σ.m ^ 2 * X σ.h σ.m ^ (-0.54 : ℝ) * X σ.h σ.m ^ (-3.8 : ℝ) * X σ.h σ.m ^ 2 =
          X σ.h σ.m ^ (-0.34 : ℝ) := by
        rw [← rpow_natCast, ← rpow_add hX, ← rpow_add hX, ← rpow_add hX]; norm_num
      linear_combination 2 * (1 + Real.log (X σ.h σ.m)) * this
    rw [eq]
    have h2 : X σ.h σ.m ^ (-0.34 : ℝ) * X σ.h σ.m ^ (0.1 : ℝ) = X σ.h σ.m ^ (-0.24 : ℝ) := by
      rw [← rpow_add hX]; norm_num
    have h3 : X σ.h σ.m ^ (-0.24 : ℝ) ≤ 1 / 2 ^ 456 := by
      calc X σ.h σ.m ^ (-0.24 : ℝ) ≤ ((2 : ℝ) ^ (1900 : ℝ)) ^ (-0.24 : ℝ) :=
            rpow_le_rpow_of_nonpos (by positivity) hXg (by norm_num)
        _ = 1 / 2 ^ 456 := by
            rw [← rpow_mul (by norm_num), show (1900 : ℝ) * -0.24 = -((456 : ℕ) : ℝ) by norm_num,
              rpow_neg (by norm_num), rpow_natCast]; ring
    have hpos : 0 ≤ X σ.h σ.m ^ (-0.34 : ℝ) := by positivity
    calc 2 * X σ.h σ.m ^ (-0.34 : ℝ) * (1 + Real.log (X σ.h σ.m))
        ≤ 2 * X σ.h σ.m ^ (-0.34 : ℝ) * (11 * X σ.h σ.m ^ (0.1 : ℝ)) := by
          have : X σ.h σ.m ^ (0.1 : ℝ) / 0.1 = 10 * X σ.h σ.m ^ (0.1 : ℝ) := by ring
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 22 * X σ.h σ.m ^ (-0.24 : ℝ) := by rw [← h2]; ring
      _ ≤ 22 / 2 ^ 456 := by rw [div_eq_mul_one_div]; gcongr
  have tA : T' * (2 ^ 73 / 1.34 * T' ^ (-1.34 : ℝ) + 2 ^ 24 / σ.D0) ≤
      2 ^ 73 / 1.34 * (1 / 2 ^ 112) + 2 ^ 354 / 2 ^ 690 := by
    rw [mul_add]
    have : T' * (2 ^ 73 / 1.34 * T' ^ (-1.34 : ℝ)) = 2 ^ 73 / 1.34 * (T' * T' ^ (-1.34 : ℝ)) := by ring
    rw [this]; gcongr
  have tB : 2 ^ 73 / 1.34 * (((2 ^ 330 : ℕ) : ℝ) ^ (1 - 1.34 : ℝ) / (1.34 - 1)) ≤
      2 ^ 73 / 1.34 * ((1 / 2 ^ 112) / (1.34 - 1)) := by
    gcongr
  rw [t4]
  with_reducible_and_instances refine error_bound_pos tA tB t5 ?_
  norm_num


set_option maxHeartbeats 800000 in
/-- smaller-full.tex (2) for six products, from the displayed estimates of Section 2. -/
theorem circlePos_of (h6 : σ.h = 6) (hb : σ.Basic) (hd3 : σ.ArcDecay) (ho : σ.OffArc)
    (he : σ.Energy) (hsd : σ.SmallDenominators) (hi : σ.IDecay) (hm : σ.MainTerm) :
    σ.CirclePos := by
  have hN : 0 < N σ.h σ.m := by rw [σ.N_eq_Q hb]; exact pow_pos (σ.Q_pos hb) 5
  have hI : (∫ θ in (0 : ℝ)..1, σ.U θ ^ σ.h * e (-(σ.m * θ))) = ∫ θ in (0 : ℝ)..1, σ.f6 θ := by
    unfold f6; rw [h6]
  unfold CirclePos; rw [hI]
  set ep : (Σ _ : ℕ, ℕ) → ℂ := fun p => e (-((p.2 : ℝ) * σ.m / p.1))
  have hTQ : 2 ^ 330 ≤ σ.Q₀ := by
    apply Nat.le_floor
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 330 ≤ 760)) (σ.Q_ge hb)
  have hdec : (N σ.h σ.m : ℂ) * (∫ θ in (0 : ℝ)..1, σ.f6 θ) =
      (∑ d ∈ Icc 1 (2 ^ 330), ram σ.m d * (σ.J (ℓ d) / (d : ℂ) ^ 6)) +
      (∑ p ∈ centers σ.Q₀, ep p * (σ.Gint p - σ.mainD p.1)) + (N σ.h σ.m : ℂ) * (∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f6 θ) := by
    have hN' : (N σ.h σ.m : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [σ.decomp hb, mul_add, mul_sum]
    refine congrArg (fun z : Complex => z + _) ?_
    have h1 : ∀ p ∈ centers σ.Q₀, (N σ.h σ.m : ℂ) * ∫ θ in σ.arc p, σ.f6 θ =
        ep p * σ.mainD p.1 + ep p * (σ.Gint p - σ.mainD p.1) := by
      intro p _
      rw [σ.arc_integral hb h6]
      simp only [ep, Gint]
      field_simp; ring
    rw [sum_congr rfl h1, sum_add_distrib]
    refine congrArg (fun z : Complex => z + _) ?_
    unfold centers; rw [sum_sigma]
    have h2 : ∀ d ∈ Icc 1 σ.Q₀, ∑ a ∈ (range d).filter (fun a => Nat.Coprime a d),
        ep ⟨d, a⟩ * σ.mainD d = ram σ.m d * σ.mainD d := by
      intro d _; rw [← sum_mul]; rfl
    rw [sum_congr rfl h2]
    unfold mainD
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ (by intros; rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hTQ⟩, h2⟩
  have hre : N σ.h σ.m * (∫ θ in (0 : ℝ)..1, σ.f6 θ).re = ((N σ.h σ.m : ℂ) * (∫ θ in (0 : ℝ)..1, σ.f6 θ)).re := by
    rw [Complex.re_ofReal_mul]
  have b1 := σ.main_sum hb h6 hi hm
  have b2 : ‖∑ p ∈ centers σ.Q₀, ep p * (σ.Gint p - σ.mainD p.1)‖ ≤
      T' * (2 ^ 73 / 1.34 * T' ^ (-1.34 : ℝ) + 2 ^ 24 / σ.D0) +
        2 ^ 73 / 1.34 * (((2 ^ 330 : ℕ) : ℝ) ^ (1 - 1.34 : ℝ) / (1.34 - 1)) := by
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (σ.err_sum hb hd3 hsd hi))
    refine sum_congr rfl fun p _ => ?_
    rw [norm_mul]; simp [ep, norm_e]
  have b3 : ‖(N σ.h σ.m : ℂ) * (∫ θ in Set.Ioc σ.c0 (σ.c0 + 1) \ σ.Marcs, σ.f6 θ)‖ ≤ N σ.h σ.m * (X σ.h σ.m ^ (-0.54 : ℝ) * σ.EB) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le]
    exact mul_le_mul_of_nonneg_left (σ.off_bound hb ho he) hN.le
  have num := σ.final_numbers hb
  have r2 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans b2)
  have r3 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans b3)
  have hpos : 0 < N σ.h σ.m * (∫ θ in (0 : ℝ)..1, σ.f6 θ).re := by
    rw [hre, hdec, Complex.add_re, Complex.add_re]
    with_reducible_and_instances exact sum_pos_of_error_bound b1 r2 r3 num
  exact pos_of_mul_pos_right hpos hN.le

end Setup
end Young.Filler
