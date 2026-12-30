/- Source: claude-short-khale, WithBV/ShortKhale/GenContourSeries.lean. -/
import WithBV.ShortKhale.GenContourInv
import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.LogDerivativeSeries

/-!
# `B^Lambda_chi` as a vertical integral of `bhat(s) Q^s (-L'/L)(1 + i xi + s)` on `Re s = 1`
-/

open Real Complex Filter MeasureTheory Set Topology ArithmeticFunction
open scoped LSeries.notation

namespace ShortKhale.Gen

open Review.Almost (lam)

/-- `-L'/L(w, chi)`. -/
noncomputable def Fχ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (w : ℂ) : ℂ :=
  -deriv χ.LFunction w / χ.LFunction w

/-- The contour integrand `bhat(s) Q^s (-L'/L)(1 + i xi + s)`. -/
noncomputable def gInt (b : ℝ → ℝ) (X : ℝ) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ξ : ℝ)
    (s : ℂ) : ℂ :=
  bhat b s * (Q X : ℂ) ^ s * Fχ χ (1 + ξ * I + s)

lemma term_identity (X : ℝ) (hQ : 0 < Q X) {d : ℕ} (χ : DirichletCharacter ℂ d) (ξ y : ℝ)
    (n : ℕ) (hn : n ≠ 0) :
    ((Λ n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) * (((n : ℝ) / Q X : ℝ) : ℂ) ^ (-(1 + y * I)) =
      (Q X : ℂ) ^ (1 + y * I) * LSeries.term (↗χ * ↗Λ) (1 + ξ * I + (1 + y * I)) n := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h1 : (((n : ℝ) / Q X : ℝ) : ℂ) ^ (-(1 + y * I)) =
      (n : ℂ) ^ (-(1 + y * I)) * (Q X : ℂ) ^ (1 + y * I) := by
    rw [div_eq_mul_inv, ofReal_mul, mul_cpow_ofReal_nonneg (Nat.cast_nonneg n)
      (inv_nonneg.mpr hQ.le), ofReal_inv_cpow hQ, neg_neg, ofReal_natCast]
  have h2 : (n : ℂ) ^ (-(1 + ξ * I)) * (n : ℂ) ^ (-(1 + y * I)) =
      ((n : ℂ) ^ (1 + ξ * I + (1 + y * I)))⁻¹ := by
    rw [← cpow_add _ _ hn0, ← cpow_neg]
    congr 1; ring
  rw [LSeries.term, if_neg hn, Pi.mul_apply, h1, div_eq_mul_inv, ← h2]
  ring

lemma norm_term_line {d : ℕ} (χ : DirichletCharacter ℂ d) (ξ y : ℝ) (n : ℕ) :
    ‖LSeries.term (↗χ * ↗Λ) (1 + ξ * I + (1 + y * I)) n‖ = ‖LSeries.term (↗χ * ↗Λ) 2 n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  congr 3
  simp; norm_num

lemma continuous_term_line {d : ℕ} (χ : DirichletCharacter ℂ d) (ξ : ℝ) (n : ℕ) :
    Continuous fun y : ℝ => LSeries.term (↗χ * ↗Λ) (1 + ξ * I + (1 + y * I)) n := by
  by_cases hn : n = 0
  · simp only [LSeries.term, hn, if_true]; exact continuous_const
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have : (fun y : ℝ => LSeries.term (↗χ * ↗Λ) (1 + ξ * I + (1 + y * I)) n) =
        fun y : ℝ => (↗χ * ↗Λ) n * (n : ℂ) ^ (-(1 + ξ * I + (1 + y * I))) := by
      funext y
      rw [LSeries.term, if_neg hn, cpow_neg, div_eq_mul_inv]
    rw [this]
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

/-- `2 pi B^Lambda_chi(xi) = int gInt(1 + i y) dy`. -/
lemma BLam_eq_integral {b : ℝ → ℝ} (hb : AdmB b) {K : ℝ}
    (hK : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → ‖bhat b s‖ ≤ K / (1 + s.im ^ 2))
    (X : ℝ) (hQ : 0 < Q X) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ξ : ℝ) :
    BLam b X χ ξ = (1 / (2 * π) : ℂ) * ∫ y : ℝ, gInt b X χ ξ (1 + y * I) := by
  set f : ℕ → ℂ := ↗χ * ↗Λ with hf
  let G : ℕ → ℝ → ℂ := fun n y =>
    bhat b (1 + y * I) * (Q X : ℂ) ^ (1 + y * I) * LSeries.term f (1 + ξ * I + (1 + y * I)) n
  let T : ℕ → ℂ := fun n =>
    ((Λ n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))
  have hbline := bhat_line_integrable hb hK (σ := 1) (by norm_num) le_rfl
  -- Step 1: the finite sum is the full series.
  have h1 : BLam b X χ ξ = ∑' n, T n := by
    rw [BLam, tsum_eq_sum (s := Finset.range (⌊Q X / 3⌋₊ + 1))]
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hlt : Q X / 3 < n := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have : b (n / Q X) = 0 := hb.eq_zero_of_gt (by rw [le_div_iff₀ hQ]; linarith)
    simp [T, this]
  -- Step 2: each term by Mellin inversion.
  have h2 : ∀ n, T n = (1 / (2 * π) : ℂ) * ∫ y, G n y := by
    intro n
    by_cases hn : n = 0
    · simp [T, G, hn, LSeries.term]
    have hx : (0 : ℝ) < n / Q X := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hQ
    have hinv := b_eq_inv hb hK hx
    simp only [T]
    rw [ofReal_mul, hinv]
    rw [show ∀ c : ℂ, (Λ n : ℂ) * ((1 / (2 * π) : ℂ) * c) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) =
      (1 / (2 * π) : ℂ) * ((Λ n : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) * c) from fun c => by ring]
    rw [← integral_const_mul]
    congr 1; congr 1; funext y
    simp only [G]
    rw [← mul_assoc, term_identity X hQ χ ξ y n hn]
    ring
  -- Step 3: interchange.
  have hGnorm : ∀ n y, ‖G n y‖ = (Q X * ‖LSeries.term f 2 n‖) * ‖bhat b (1 + y * I)‖ := by
    intro n y
    simp only [G]
    rw [norm_mul, norm_mul, norm_term_line, norm_cpow_eq_rpow_re_of_pos hQ]
    simp; ring
  have hGint : ∀ n, Integrable (G n) := by
    intro n
    refine Integrable.mono' (hbline.norm.const_mul (Q X * ‖LSeries.term f 2 n‖)) ?_
      (Eventually.of_forall fun y => (hGnorm n y).le)
    apply Continuous.aestronglyMeasurable
    exact ((hb.bhat_differentiable.continuous.comp (by fun_prop)).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hQ.ne')))).mul
      (continuous_term_line χ ξ n)
  have hGsum : Summable fun n => ∫ y, ‖G n y‖ := by
    have : (fun n => ∫ y, ‖G n y‖) =
        fun n => (Q X * ∫ y : ℝ, ‖bhat b (1 + y * I)‖) * ‖LSeries.term f 2 n‖ := by
      funext n
      simp_rw [hGnorm, integral_const_mul]
      ring
    rw [this]
    exact (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := 2) (by norm_num)).norm.mul_left _
  have h3 : ∑' n, T n = (1 / (2 * π) : ℂ) * ∫ y, ∑' n, G n y := by
    simp_rw [h2]
    rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hGint hGsum]
  -- Step 4: the series is `-L'/L`.
  rw [h1, h3]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [G, gInt, Fχ]
  rw [tsum_mul_left]
  congr 1
  have hre : 1 < (1 + ξ * I + (1 + y * I)).re := by norm_num
  rw [BombieriVinogradov.SiegelWalfisz.neg_logDeriv_LFunction_eq_twist_vonMangoldt χ hre]
  rfl

end ShortKhale.Gen
