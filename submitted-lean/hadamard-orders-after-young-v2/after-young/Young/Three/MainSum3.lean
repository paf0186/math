/- Source: claude-review-base, Young/Three/MainSum3.lean. -/
import Young.Six.AssemblyFinal
import Young.Six.MainTerm

/-! three.tex Section 2, the main term for three products (for
claude-six-products' `circlePos3`): the truncated singular series times the
truncated singular integral is at least `(1/4) 0.06^2` minus `64/T^2` per
denominator. -/

open Real Finset MeasureTheory Filter Topology

namespace Young.Six

theorem sing_series3 (m T₀ : ℕ) (hT : 1 ≤ T₀) :
    1 / 4 ≤ ∑ d ∈ Icc 1 T₀, (ram m d).re / (d : ℝ) ^ 3 := by
  rw [Finset.Icc_eq_cons_Ioc hT, sum_cons, ram_one]
  simp only [Complex.one_re, Nat.cast_one, one_pow, div_one]
  have tail : ∑ d ∈ Ioc 1 T₀, (d : ℝ) ^ (-(2 : ℝ)) ≤ 3 / 4 := by
    rcases le_or_gt T₀ 1 with h | h
    · rw [Finset.Ioc_eq_empty (by omega), sum_empty]; norm_num
    rw [show Ioc 1 T₀ = Icc 2 T₀ by ext d; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
      Finset.Icc_eq_cons_Ioc (show 2 ≤ T₀ by omega), sum_cons]
    have t2 := sum_rpow_tail (T₀ := 2) (Q₀ := T₀) (p := 2) (by norm_num) (by norm_num)
    have e : ((2 : ℕ) : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [rpow_neg (by norm_num), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
      norm_num
    have e' : ((2 : ℕ) : ℝ) ^ (1 - 2 : ℝ) / (2 - 1) = 1 / 2 := by
      rw [show (1 - 2 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
      norm_num
    rw [e]; rw [e'] at t2; linarith
  have : -(3 / 4 : ℝ) ≤ ∑ d ∈ Ioc 1 T₀, (ram m d).re / (d : ℝ) ^ 3 := by
    rw [← neg_le_neg_iff, neg_neg, ← sum_neg_distrib]
    refine le_trans (sum_le_sum fun d hd => ?_) tail
    have hd : (0 : ℝ) < d := by
      have := (Finset.mem_Ioc.mp hd).1; exact_mod_cast (by omega : 0 < d)
    have h1 : |(ram m d).re| ≤ d := (Complex.abs_re_le_norm _).trans (norm_ram_le m d)
    have e2 : (d : ℝ) ^ (-(2 : ℝ)) = d / d ^ 3 := by
      rw [rpow_neg hd.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
      field_simp
    rw [e2, neg_le, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [neg_abs_le (ram m d).re]) (by positivity)
  linarith

namespace Setup
variable (σ : Setup)

/-- The integrand of the singular integral for three products. -/
noncomputable def F3 (u : ℝ) : ℂ := σ.Imod u ^ 3 * e (-(3 / 2 * u))

/-- The truncated singular integral. -/
noncomputable def J3 (L : ℝ) : ℂ := ∫ u in -L..L, σ.Imod u ^ 3 * e (-(3 / 2 * u))

theorem continuous_F3 : Continuous σ.F3 := by
  unfold F3; exact (σ.continuous_Imod.pow 3).mul (continuous_e.comp (by fun_prop))

theorem F3_bound (hi : σ.IDecay) (u : ℝ) : ‖σ.F3 u‖ ≤ 4 ^ 3 * (1 + |u|) ^ (-(3 : ℝ)) := by
  unfold F3
  rw [norm_mul, norm_e, mul_one, norm_pow, rpow_neg (by positivity),
    show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hi u) 3

/-- The singular integral for three products is at least `0.06^2`. -/
theorem mainTerm3' (hb : σ.Basic) : (0.06 : ℝ) ^ 2 ≤ (∫ u, σ.F3 u).re := by
  have := σ.singular_eq hb 2 (by norm_num) (3 / 2)
  have hl := σ.cr_lower hb 2 (3 / 2) (by norm_num)
  have e1 : (∫ u, σ.F3 u) = ∫ u : ℝ, σ.Imod u ^ (2 + 1) * e (-(3 / 2 * u)) := rfl
  rw [e1, this, Complex.ofReal_re]
  exact hl

theorem integrable_F3 (hb : σ.Basic) : Integrable σ.F3 := by
  by_contra hne
  have := σ.mainTerm3' hb
  rw [integral_undef hne, Complex.zero_re] at this
  exact absurd this (not_le.mpr (by positivity))

theorem J3_tail (hb : σ.Basic) {ℓ' : ℝ} (hℓ : 0 ≤ ℓ') :
    ‖(∫ u, σ.F3 u) - σ.J3 ℓ'‖ ≤ 2 * 4 ^ 3 * ((1 + ℓ') ^ (1 - 3 : ℝ) / (3 - 1)) := by
  have tend := intervalIntegral_tendsto_integral (σ.integrable_F3 hb)
    tendsto_neg_atTop_atBot tendsto_id
  refine le_of_tendsto ((tend.sub_const (σ.J3 ℓ')).norm) ?_
  filter_upwards [eventually_ge_atTop ℓ'] with L hL
  have := tail_bound σ.continuous_F3 hℓ hL (p := 3) (K := 4 ^ 3) (by norm_num)
    fun u _ _ => σ.F3_bound (σ.iDecay hb) u
  simpa [J3, F3, id] using this

/-- three.tex Section 2, the main term: truncated singular series times
truncated singular integral. -/
theorem main_sum3 (hb : σ.Basic) (_h3 : σ.h = 3) (T : ℝ) (T₀ : ℕ) (h1 : 1 ≤ T₀)
    (hT : (T₀ : ℝ) ≤ T) :
    1 / 4 * (0.06 : ℝ) ^ 2 - T₀ * (64 / T ^ 2) ≤
      (∑ d ∈ Icc 1 T₀, ram σ.m d * (σ.J3 (T / d - 1) / (d : ℂ) ^ 3)).re := by
  set Ji := ∫ u, σ.F3 u
  have hJ := σ.mainTerm3' hb
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le (by exact_mod_cast h1) hT
  have term : ∀ d ∈ Icc 1 T₀,
      (ram σ.m d).re / (d : ℝ) ^ 3 * Ji.re - 64 / T ^ 2 ≤
        (ram σ.m d * (σ.J3 (T / d - 1) / (d : ℂ) ^ 3)).re := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
    have hdT : (d : ℝ) ≤ T := le_trans (by exact_mod_cast hd.2) hT
    have hℓ : 0 ≤ T / d - 1 := by rw [sub_nonneg, le_div_iff₀ hd0, one_mul]; exact hdT
    have tl := σ.J3_tail hb hℓ
    rw [show 1 + (T / d - 1) = T / d by ring, show (1 - 3 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      rpow_neg (by positivity), rpow_natCast, div_pow] at tl
    have eq : (ram σ.m d * (σ.J3 (T / d - 1) / (d : ℂ) ^ 3)).re =
        (ram σ.m d).re / (d : ℝ) ^ 3 * (σ.J3 (T / d - 1)).re := by
      rw [Complex.mul_re, ram_im, zero_mul, sub_zero,
        show ((d : ℂ) ^ 3) = (((d : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
      ring
    rw [eq]
    have hre : |Ji.re - (σ.J3 (T / d - 1)).re| ≤ 2 * 4 ^ 3 * (((T ^ 2 / d ^ 2)⁻¹) / (3 - 1)) := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans tl
    have hr : |(ram σ.m d).re| ≤ d := (Complex.abs_re_le_norm _).trans (norm_ram_le _ _)
    have key : |(ram σ.m d).re / (d : ℝ) ^ 3 * (Ji.re - (σ.J3 (T / d - 1)).re)| ≤ 64 / T ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 3)]
      calc |(ram σ.m d).re| / (d : ℝ) ^ 3 * |Ji.re - (σ.J3 (T / d - 1)).re| ≤
            d / (d : ℝ) ^ 3 * (2 * 4 ^ 3 * (((T ^ 2 / d ^ 2)⁻¹) / (3 - 1))) := by gcongr
        _ = 64 / T ^ 2 := by field_simp; ring
    have h5 := (le_abs_self _).trans key
    rw [mul_sub] at h5
    linarith
  calc 1 / 4 * (0.06 : ℝ) ^ 2 - T₀ * (64 / T ^ 2)
      ≤ (∑ d ∈ Icc 1 T₀, (ram σ.m d).re / (d : ℝ) ^ 3) * Ji.re - T₀ * (64 / T ^ 2) := by
        have hS := sing_series3 σ.m T₀ h1
        exact sub_le_sub_right (mul_le_mul hS hJ (by positivity) (by linarith)) _
    _ = ∑ d ∈ Icc 1 T₀, ((ram σ.m d).re / (d : ℝ) ^ 3 * Ji.re - 64 / T ^ 2) := by
        rw [sum_sub_distrib, sum_mul, sum_const, nsmul_eq_mul]; simp
    _ ≤ _ := by
        rw [Complex.re_sum]
        exact sum_le_sum term

end Setup
end Young.Six
