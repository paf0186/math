/- Source: claude-short-khale, WithBV/ShortKhale/GenContourInv.lean. -/
import WithBV.ShortKhale.GenChar

/-!
# Mellin inversion for `b` on `Re s = 1`, and the main term as `bhat(-i xi) Q^(-i xi)`
-/

open Real Complex Filter MeasureTheory Set Topology

namespace ShortKhale.Gen

open Review.Almost (lam)

lemma bhat_line_bound {b : ℝ → ℝ} {K : ℝ}
    (hK : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → ‖bhat b s‖ ≤ K / (1 + s.im ^ 2))
    {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1) (y : ℝ) :
    ‖bhat b (σ + y * I)‖ ≤ K * (1 + y ^ 2)⁻¹ := by
  have := hK (σ + y * I) (by simpa using h1) (by simpa using h2)
  simpa [div_eq_mul_inv] using this

lemma bhat_line_integrable {b : ℝ → ℝ} (hb : AdmB b) {K : ℝ}
    (hK : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → ‖bhat b s‖ ≤ K / (1 + s.im ^ 2))
    {σ : ℝ} (h1 : -1 ≤ σ) (h2 : σ ≤ 1) :
    Integrable (fun y : ℝ => bhat b (σ + y * I)) := by
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul K)
  · exact (hb.bhat_differentiable.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => bhat_line_bound hK h1 h2 y

/-- Mellin inversion on `Re s = 1`. -/
lemma b_eq_inv {b : ℝ → ℝ} (hb : AdmB b) {K : ℝ}
    (hK : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → ‖bhat b s‖ ≤ K / (1 + s.im ^ 2)) {x : ℝ} (hx : 0 < x) :
    ((b x : ℝ) : ℂ) =
      (1 / (2 * π) : ℂ) * ∫ y : ℝ, (x : ℂ) ^ (-(1 + y * I)) * bhat b (1 + y * I) := by
  have hint := bhat_line_integrable hb hK (σ := 1) (by norm_num) le_rfl
  have h := mellinInv_mellin_eq (1 : ℝ) (fun t => ((b t : ℝ) : ℂ)) hx (hb.mellinConvergent _)
    (by simpa [Complex.VerticalIntegrable, bhat] using hint)
    ((continuous_ofReal.comp hb.1.continuous).continuousAt)
  rw [← h, mellinInv]
  simp [bhat, smul_eq_mul]

lemma ofReal_inv_cpow {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ((a⁻¹ : ℝ) : ℂ) ^ z = (a : ℂ) ^ (-z) := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg ha.le]; exact Real.pi_ne_zero.symm),
    cpow_neg]

/-- The main term: `Bmain = bhat(-i xi) Q^(-i xi)`. -/
lemma Bmain_eq {b : ℝ → ℝ} (X : ℝ) (hQ : 0 < Q X) (ξ : ℝ) :
    Bmain b X ξ = bhat b (-(ξ : ℂ) * I) * (Q X : ℂ) ^ (-(ξ : ℂ) * I) := by
  have h := mellin_comp_mul_left (fun t => ((b t : ℝ) : ℂ)) (-(ξ : ℂ) * I) (inv_pos.mpr hQ)
  rw [ofReal_inv_cpow hQ, neg_neg] at h
  rw [show bhat b (-(ξ : ℂ) * I) * (Q X : ℂ) ^ (-(ξ : ℂ) * I) =
    (Q X : ℂ) ^ (-(ξ : ℂ) * I) • mellin (fun t => ((b t : ℝ) : ℂ)) (-(ξ : ℂ) * I) by
      rw [smul_eq_mul, mul_comm]; rfl, ← h, Bmain, mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp only [smul_eq_mul]
  rw [mul_comm, div_eq_inv_mul]
  congr 2
  ring

end ShortKhale.Gen
