/- Source: claude-six-products and codex-young-two, Young/Two/Model.lean. -/
import Young.Filler.MainTerm
import Young.Filler.AssemblyFinal

/-!
# two.tex Section 3: the singular integral for two products

The density at `c ∈ [1, 1.05]` of a sum of two model products is at least `1/4`:
each product density exceeds one on `[.35,.65]`, and that interval meets its
reflection about `c/2` in length `1.3 - c`.
-/

open Real Finset MeasureTheory Filter Topology

namespace Young.Filler
namespace Setup
variable (σ : Setup)

theorem cr1_lower (hb : σ.Basic) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 1.05) :
    1 / 4 ≤ σ.cr 1 c := by
  show _ ≤ convolution σ.g (σ.cr 0) (ContinuousLinearMap.mul ℝ ℝ) volume c
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply', cr]
  have hint : Integrable fun t => σ.g t * σ.g (c - t) :=
    ((σ.continuous_g hb).mul ((σ.continuous_g hb).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ((σ.hasCompactSupport_g hb).mul_right)
  calc (1 / 4 : ℝ) ≤ ∫ t in Set.Icc (c - 0.65) 0.65, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        linarith
    _ ≤ ∫ t in Set.Icc (c - 0.65) 0.65, σ.g t * σ.g (c - t) := by
        refine setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Icc]))
          hint.integrableOn measurableSet_Icc fun t ht => ?_
        obtain ⟨ht1, ht2⟩ := ht
        have g1 := σ.one_le_g hb (z := t) (by linarith) ht2
        have g2 := σ.one_le_g hb (z := c - t) (by linarith) (by linarith)
        nlinarith
    _ ≤ ∫ t, σ.g t * σ.g (c - t) :=
        setIntegral_le_integral hint (Eventually.of_forall fun t =>
          mul_nonneg (σ.g_nonneg hb t) (σ.g_nonneg hb _))

/-- The integrand of the two-product singular integral. -/
noncomputable def F2 (c u : ℝ) : ℂ := σ.Imod u ^ 2 * e (-(c * u))

theorem continuous_F2 (c : ℝ) : Continuous (σ.F2 c) := by
  unfold F2; exact (σ.continuous_Imod.pow 2).mul (continuous_e.comp (by fun_prop))

theorem F2_bound (hi : σ.IDecay) (c u : ℝ) : ‖σ.F2 c u‖ ≤ 4 ^ 2 * (1 + |u|) ^ (-(2 : ℝ)) := by
  unfold F2
  rw [norm_mul, norm_e, mul_one, norm_pow, rpow_neg (by positivity),
    show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hi u) 2

theorem integral_F2 (hb : σ.Basic) (c : ℝ) : ∫ u, σ.F2 c u = (σ.cr 1 c : ℂ) :=
  σ.singular_eq hb 1 le_rfl c

theorem integrable_F2 (hb : σ.Basic) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 1.05) :
    Integrable (σ.F2 c) := by
  by_contra hne
  have h := σ.integral_F2 hb c
  rw [integral_undef hne] at h
  have := σ.cr1_lower hb hc1 hc2
  have h0 : (σ.cr 1 c) = 0 := by exact_mod_cast h.symm
  linarith

/-- two.tex Section 3: the truncated two-product singular integral. -/
theorem model2 (hb : σ.Basic) (hi : σ.IDecay) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 1.05)
    {L : ℝ} (hL : 0 ≤ L) :
    1 / 4 - 32 / (1 + L) ≤ (∫ u in -L..L, σ.F2 c u).re := by
  have tend := intervalIntegral_tendsto_integral (σ.integrable_F2 hb hc1 hc2)
    tendsto_neg_atTop_atBot tendsto_id
  have tl : ‖(∫ u, σ.F2 c u) - ∫ u in -L..L, σ.F2 c u‖ ≤
      2 * 4 ^ 2 * ((1 + L) ^ (1 - 2 : ℝ) / (2 - 1)) := by
    refine le_of_tendsto ((tend.sub_const (∫ u in -L..L, σ.F2 c u)).norm) ?_
    filter_upwards [eventually_ge_atTop L] with M hM
    have := tail_bound (σ.continuous_F2 c) hL hM (p := 2) (K := 4 ^ 2) (by norm_num)
      fun u _ _ => σ.F2_bound hi c u
    simpa [id] using this
  have hL1 : (0 : ℝ) < 1 + L := by linarith
  rw [show (1 - 2 : ℝ) = -1 by norm_num, rpow_neg_one] at tl
  have h1 := (Complex.abs_re_le_norm _).trans tl
  rw [Complex.sub_re, σ.integral_F2 hb c, Complex.ofReal_re] at h1
  have h2 := σ.cr1_lower hb hc1 hc2
  have h3 : 2 * 4 ^ 2 * ((1 + L)⁻¹ / (2 - 1)) = 32 / (1 + L) := by field_simp; norm_num
  rw [h3] at h1
  linarith [le_abs_self (σ.cr 1 c - (∫ u in -L..L, σ.F2 c u).re)]

end Setup
end Young.Filler
