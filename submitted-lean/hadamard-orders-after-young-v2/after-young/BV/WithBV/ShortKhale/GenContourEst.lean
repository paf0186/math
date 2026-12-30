/- Source: claude-short-khale, WithBV/ShortKhale/GenContourEst.lean. -/
import WithBV.ShortKhale.GenContourShift

/-!
# The contour estimate for one character

`contour_estimate`: given the zero-free rectangle and bounds `CL` for `-L'/L` on its left and
horizontal edges and `Z` on `Re w = 2`,
`|B^Lambda_chi - delta_chi Bmain| <= (2 pi)^(-1) (2KQZ/H + 4KQ CL/(1+H^2) + pi K Q^(-eta) CL)`.
-/

open Real Complex Filter MeasureTheory Set Topology Asymptotics

namespace ShortKhale.Gen

open Review.Almost (lam)

lemma arctan_tail {H : ℝ} (hH : 0 < H) : π / 2 - Real.arctan H ≤ H⁻¹ := by
  rw [← Real.arctan_inv_of_pos hH]
  have h := Real.le_tan (Real.arctan_nonneg.mpr (inv_nonneg.mpr hH.le))
    (Real.arctan_lt_pi_div_two _)
  rwa [Real.tan_arctan] at h

lemma integral_inv_one_add_sq_sym (H : ℝ) :
    ∫ y in (-H)..H, (1 + y ^ 2)⁻¹ = 2 * Real.arctan H := by
  have := integral_inv_one_add_sq (a := -H) (b := H)
  rw [this, Real.arctan_neg]; ring

/-- The tail of a vertical integral. -/
lemma tail_bound {f : ℝ → ℂ} (hf : Integrable f) {c H : ℝ} (hc : 0 ≤ c) (hH : 0 < H)
    (hb : ∀ y, ‖f y‖ ≤ c * (1 + y ^ 2)⁻¹) :
    ‖(∫ y, f y) - ∫ y in (-H)..H, f y‖ ≤ 2 * c / H := by
  set s := Ioc (-H) H
  have hg : Integrable (fun y : ℝ => c * (1 + y ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul c
  have h1 : (∫ y, f y) - ∫ y in (-H)..H, f y = ∫ y in sᶜ, f y := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_add_compl measurableSet_Ioc hf]
    ring
  have h2 : ∫ y in sᶜ, c * (1 + y ^ 2)⁻¹ = c * (π - 2 * Real.arctan H) := by
    have e := integral_add_compl (s := s) measurableSet_Ioc hg
    have e2 : ∫ x, c * (1 + x ^ 2)⁻¹ = c * π := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    have e3 : ∫ x in s, c * (1 + x ^ 2)⁻¹ = c * (2 * Real.arctan H) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
        integral_inv_one_add_sq_sym]
    rw [e2, e3] at e
    linarith
  rw [h1]
  calc ‖∫ y in sᶜ, f y‖ ≤ ∫ y in sᶜ, c * (1 + y ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hg.integrableOn (Eventually.of_forall hb)
    _ = c * (π - 2 * Real.arctan H) := h2
    _ = 2 * c * (π / 2 - Real.arctan H) := by ring
    _ ≤ 2 * c * H⁻¹ := mul_le_mul_of_nonneg_left (arctan_tail hH) (by positivity)
    _ = 2 * c / H := by ring

lemma norm_gInt {b : ℝ → ℝ} (X : ℝ) (hQ : 0 < Q X) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (ξ : ℝ) (s : ℂ) :
    ‖gInt b X χ ξ s‖ = ‖bhat b s‖ * Q X ^ s.re * ‖Fχ χ (1 + ξ * I + s)‖ := by
  rw [gInt, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hQ]

/-- The estimate for one character, all parameters explicit. -/
theorem contour_estimate {b : ℝ → ℝ} (hb : AdmB b) {K : ℝ} (hK0 : 0 < K)
    (hK : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 1 → ‖bhat b s‖ ≤ K / (1 + s.im ^ 2))
    (X : ℝ) (hQ1 : 1 ≤ Q X) {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (ξ : ℝ)
    {η H CL Z : ℝ} (hη : 0 < η) (hη1 : η < 1) (hH : |ξ| < H) (hCL : 0 ≤ CL) (hZ : 0 ≤ Z)
    (hnz : ∀ s : ℂ, -η ≤ s.re → s.re ≤ 1 → |s.im| ≤ H → (1 + ξ * I + s ≠ 1 ∨ χ ≠ 1) →
      χ.LFunction (1 + ξ * I + s) ≠ 0)
    (hFL : ∀ s : ℂ, -η ≤ s.re → s.re ≤ 1 → |s.im| ≤ H → (s.re = -η ∨ |s.im| = H) →
      ‖Fχ χ (1 + ξ * I + s)‖ ≤ CL)
    (hF2 : ∀ y : ℝ, ‖Fχ χ (1 + ξ * I + (1 + y * I))‖ ≤ Z) :
    ‖BLam b X χ ξ - (if χ = 1 then Bmain b X ξ else 0)‖ ≤
      (1 / (2 * π)) * (2 * (K * Q X * Z) / H + 4 * K * Q X * CL / (1 + H ^ 2) +
        π * K * Q X ^ (-η) * CL) := by
  have hQ : 0 < Q X := by linarith
  have hH0 : 0 < H := lt_of_le_of_lt (abs_nonneg _) hH
  set g := gInt b X χ ξ with hgdef
  set A : ℂ := if χ = 1 then bhat b (-(ξ : ℂ) * I) * (Q X : ℂ) ^ (-(ξ : ℂ) * I) else 0 with hA
  have hAeq : (if χ = 1 then Bmain b X ξ else 0) = A := by
    rw [hA]; split_ifs <;> simp [Bmain_eq X hQ ξ]
  rw [hAeq]
  have hser := BLam_eq_integral hb hK X hQ χ ξ
  have hrect := rect_identity hb X hQ χ ξ hη hη1 hH hnz
  rw [← hA] at hrect
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul] at hrect
  have e1 : (-(η : ℂ) - H * I).re = -η := by simp
  have e2 : (-(η : ℂ) - H * I).im = -H := by simp
  have e3 : ((1 : ℂ) + H * I).re = 1 := by simp
  have e4 : ((1 : ℂ) + H * I).im = H := by simp
  rw [e1, e2, e3, e4] at hrect
  set Hb := ∫ x in (-η)..1, g (x + (-H : ℝ) * I) with hHb
  set Ht := ∫ x in (-η)..1, g (x + (H : ℝ) * I) with hHt
  set J := ∫ y in (-H)..H, g (((1 : ℝ) : ℂ) + y * I) with hJ
  set Vl := ∫ y in (-H)..H, g (((-η : ℝ) : ℂ) + y * I) with hVl
  set Fint := ∫ y : ℝ, g (1 + y * I) with hFint
  -- pointwise bound on the right line
  have hright : ∀ y : ℝ, ‖g (1 + y * I)‖ ≤ (K * Q X * Z) * (1 + y ^ 2)⁻¹ := by
    intro y
    rw [hgdef, norm_gInt X hQ χ ξ]
    have hb1 := hK (1 + y * I) (by simp) (by simp)
    simp only [add_re, one_re, mul_re, I_re, ofReal_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, one_im, mul_im, zero_add] at hb1 ⊢
    rw [Real.rpow_one]
    calc ‖bhat b (1 + y * I)‖ * Q X * ‖Fχ χ (1 + ξ * I + (1 + y * I))‖
        ≤ (K / (1 + y ^ 2)) * Q X * Z :=
          mul_le_mul (mul_le_mul_of_nonneg_right hb1 hQ.le) (hF2 y) (norm_nonneg _)
            (by positivity)
      _ = K * Q X * Z * (1 + y ^ 2)⁻¹ := by ring
  -- integrability on the right line
  have hcont : Continuous fun y : ℝ => g (1 + y * I) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hw1 : 1 + ξ * I + (1 + y * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hL : χ.LFunction (1 + ξ * I + (1 + y * I)) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hw1) (by simp)
    exact ContinuousAt.comp (g := g) (f := fun y : ℝ => (1 : ℂ) + y * I)
      (gInt_differentiableAt hb X hQ χ ξ (Or.inl hw1) hL).continuousAt
      (by fun_prop : Continuous fun y : ℝ => (1 : ℂ) + y * I).continuousAt
  have hint : Integrable fun y : ℝ => g (1 + y * I) :=
    Integrable.mono' (integrable_inv_one_add_sq.const_mul (K * Q X * Z))
      hcont.aestronglyMeasurable (Eventually.of_forall hright)
  have htail := tail_bound hint (by positivity) hH0 hright
  have hJeq : J = ∫ y in (-H)..H, g (1 + y * I) := by simp [hJ]
  rw [← hJeq] at htail
  -- the left edge
  have hVlb : ‖Vl‖ ≤ π * K * Q X ^ (-η) * CL := by
    have hle : ∀ y ∈ Ioc (-H) H, ‖g (((-η : ℝ) : ℂ) + y * I)‖ ≤ (K * Q X ^ (-η) * CL) * (1 + y ^ 2)⁻¹ := by
      intro y hy
      rw [hgdef, norm_gInt X hQ χ ξ]
      have hre : (((-η : ℝ) : ℂ) + y * I).re = -η := by simp
      have him : (((-η : ℝ) : ℂ) + y * I).im = y := by simp
      have hb1 := hK (((-η : ℝ) : ℂ) + y * I) (by rw [hre]; linarith) (by rw [hre]; linarith)
      have hF := hFL (((-η : ℝ) : ℂ) + y * I) (by rw [hre]) (by rw [hre]; linarith)
        (by rw [him]; exact abs_le.mpr ⟨hy.1.le, hy.2⟩) (Or.inl hre)
      rw [hre]; rw [him] at hb1
      calc ‖bhat b (((-η : ℝ) : ℂ) + y * I)‖ * Q X ^ (-η) * ‖Fχ χ (1 + ξ * I + (((-η : ℝ) : ℂ) + y * I))‖
          ≤ (K / (1 + y ^ 2)) * Q X ^ (-η) * CL :=
            mul_le_mul (mul_le_mul_of_nonneg_right hb1 (by positivity)) hF (norm_nonneg _)
              (by positivity)
        _ = K * Q X ^ (-η) * CL * (1 + y ^ 2)⁻¹ := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -H ≤ H)
      (Eventually.of_forall hle)
      ((integrable_inv_one_add_sq.const_mul (K * Q X ^ (-η) * CL)).intervalIntegrable)
    rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq_sym] at this
    calc ‖Vl‖ ≤ K * Q X ^ (-η) * CL * (2 * Real.arctan H) := this
      _ ≤ K * Q X ^ (-η) * CL * π := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [Real.arctan_lt_pi_div_two H]
      _ = π * K * Q X ^ (-η) * CL := by ring
  -- the horizontal edges
  have hhor : ∀ y : ℝ, |y| = H →
      ‖∫ x in (-η)..1, g (x + (y : ℂ) * I)‖ ≤ (K * (1 + H ^ 2)⁻¹ * Q X * CL) * |1 - -η| := by
    intro y hy
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    rw [hgdef, norm_gInt X hQ χ ξ]
    have hre : ((x : ℂ) + y * I).re = x := by simp
    have him : ((x : ℂ) + y * I).im = y := by simp
    have hb1 := hK ((x : ℂ) + y * I) (by rw [hre]; linarith [hx.1]) (by rw [hre]; exact hx.2)
    have hF := hFL ((x : ℂ) + y * I) (by rw [hre]; linarith [hx.1]) (by rw [hre]; exact hx.2)
      (by rw [him, hy]) (Or.inr (by rw [him, hy]))
    rw [him, ← sq_abs, hy] at hb1
    rw [hre]
    have hQx : Q X ^ x ≤ Q X := by
      calc Q X ^ x ≤ Q X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 hx.2
        _ = Q X := Real.rpow_one _
    calc ‖bhat b ((x : ℂ) + y * I)‖ * Q X ^ x * ‖Fχ χ (1 + ξ * I + ((x : ℂ) + y * I))‖
        ≤ (K / (1 + H ^ 2)) * Q X * CL :=
          mul_le_mul (mul_le_mul hb1 hQx (by positivity) (by positivity)) hF (norm_nonneg _)
            (by positivity)
      _ = K * (1 + H ^ 2)⁻¹ * Q X * CL := by ring
  have hHbb : ‖Hb‖ ≤ 2 * K * Q X * CL / (1 + H ^ 2) := by
    have := hhor (-H) (by rw [abs_neg, abs_of_pos hH0])
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - -η)] at this
    calc ‖Hb‖ ≤ K * (1 + H ^ 2)⁻¹ * Q X * CL * (1 - -η) := by
          simpa [hHb] using this
      _ ≤ K * (1 + H ^ 2)⁻¹ * Q X * CL * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * K * Q X * CL / (1 + H ^ 2) := by ring
  have hHtb : ‖Ht‖ ≤ 2 * K * Q X * CL / (1 + H ^ 2) := by
    have := hhor H (abs_of_pos hH0)
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - -η)] at this
    calc ‖Ht‖ ≤ K * (1 + H ^ 2)⁻¹ * Q X * CL * (1 - -η) := by
          simpa [hHt] using this
      _ ≤ K * (1 + H ^ 2)⁻¹ * Q X * CL * 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * K * Q X * CL / (1 + H ^ 2) := by ring
  -- assemble
  have hrect' : I * (J - 2 * π * A) = -Hb + Ht + I * Vl := by
    linear_combination hrect
  have hJA : ‖J - 2 * π * A‖ ≤ ‖Hb‖ + ‖Ht‖ + ‖Vl‖ := by
    have h := congrArg norm hrect'
    rw [norm_mul, Complex.norm_I, one_mul] at h
    rw [h]
    calc ‖-Hb + Ht + I * Vl‖ ≤ ‖-Hb + Ht‖ + ‖I * Vl‖ := norm_add_le _ _
      _ ≤ (‖Hb‖ + ‖Ht‖) + ‖Vl‖ := by
          gcongr
          · exact (norm_add_le _ _).trans (by rw [norm_neg])
          · rw [norm_mul, Complex.norm_I, one_mul]
  have hBL : BLam b X χ ξ - A = (1 / (2 * π) : ℂ) * ((Fint - J) + (J - 2 * π * A)) := by
    rw [hser]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring
  rw [hBL, norm_mul]
  have hn : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖(Fint - J) + (J - 2 * π * A)‖ ≤ ‖Fint - J‖ + ‖J - 2 * π * A‖ := norm_add_le _ _
    _ ≤ 2 * (K * Q X * Z) / H + (‖Hb‖ + ‖Ht‖ + ‖Vl‖) := add_le_add htail hJA
    _ ≤ 2 * (K * Q X * Z) / H + (2 * K * Q X * CL / (1 + H ^ 2) +
          2 * K * Q X * CL / (1 + H ^ 2) + π * K * Q X ^ (-η) * CL) := by
        gcongr
    _ = _ := by ring

end ShortKhale.Gen
