/- Source: claude-short-khale, WithBV/ShortKhale/GenContourFinal.lean. -/
import WithBV.ShortKhale.GenContourEst
import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.LFunctionLogDerivativeRightHalfPlaneBound

/-!
# deduction.tex Lemma 4: the contour step

`vkCharOfLogDeriv`: for every admissible `b`, `ZeroFreeStrip` and `LogDerivStrip` give
`VKChar b`, with `eta = (log X)^(-7/10)`, `H = X^3` and `CL = (log X)^2` in
`contour_estimate`.
-/

open Real Complex Filter MeasureTheory Set Topology Asymptotics

namespace ShortKhale.Gen

open Review.Almost (lam)

lemma ev_rpow_le_rpow {p q : ℝ} (hpq : p < q) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, u ^ p ≤ c * u ^ q := by
  filter_upwards [(tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < q - p)).eventually
    (ge_mem_nhds hc), eventually_gt_atTop (0 : ℝ)] with u hu hu0
  have : u ^ p = u ^ (-(q - p)) * u ^ q := by
    rw [← Real.rpow_add hu0]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hu0.le _)

/-- The final inequality in `u = log X`. -/
lemma ev_final (C : ℝ) (hC : 0 < C) :
    ∀ᶠ u : ℝ in atTop,
      C * u ^ 2 * Real.exp (-(u ^ (3 / 10 : ℝ) - u ^ (1 / 5 : ℝ))) ≤
        Real.exp (-(u ^ (0.29 : ℝ))) := by
  filter_upwards [ev_log_le (3 / 10) (1 / 8) (by norm_num) (by norm_num),
    ev_rpow_le_rpow (by norm_num : (1 / 5 : ℝ) < 3 / 10) (by norm_num : (0 : ℝ) < 1 / 4),
    ev_rpow_le_rpow (by norm_num : (0.29 : ℝ) < 3 / 10) (by norm_num : (0 : ℝ) < 1 / 4),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).eventually_ge_atTop (4 * Real.log C),
    eventually_gt_atTop (0 : ℝ)] with u h1 h2 h3 h4 hu0
  have hCu : C * u ^ 2 = Real.exp (Real.log C + 2 * Real.log u) := by
    rw [Real.exp_add, Real.exp_log hC, ← Real.log_rpow hu0, Real.exp_log (by positivity)]
    norm_cast
  rw [hCu, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

lemma Fχ_norm_eq {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (w : ℂ) :
    ‖Fχ χ w‖ = ‖logDeriv χ.LFunction w‖ := by
  rw [Fχ, logDeriv_apply, neg_div, norm_neg]

/-- The asymptotic comparison of the three error terms. -/
lemma final_asym {K Z C u Qv H η : ℝ} (hK0 : 0 < K) (hZ0 : 0 ≤ Z)
    (hC : C = 2 * K * Z + 4 * K + π * K + 1) (hu2 : 2 ≤ u)
    (hQ : Qv = Real.exp (u - u ^ (9 / 10 : ℝ))) (hH : H = Real.exp (3 * u))
    (hη : η = u ^ (-(7 / 10 : ℝ)))
    (hfin : C * u ^ 2 * Real.exp (-(u ^ (3 / 10 : ℝ) - u ^ (1 / 5 : ℝ))) ≤
      Real.exp (-(u ^ (0.29 : ℝ)))) :
    1 / (2 * π) * (2 * (K * Qv * Z) / H + 4 * K * Qv * u ^ 2 / (1 + H ^ 2) +
        π * K * Qv ^ (-η) * u ^ 2) ≤ Real.exp (-(u ^ (0.29 : ℝ))) := by
  have hu0 : 0 < u := by linarith
  set E := Real.exp (-(u ^ (3 / 10 : ℝ) - u ^ (1 / 5 : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hu1 : 1 ≤ u ^ 2 := by nlinarith
  have h9 : 0 ≤ u ^ (9 / 10 : ℝ) := Real.rpow_nonneg hu0.le _
  have hexp_le : ∀ a : ℝ, 2 * u ≤ a → Real.exp (-a) ≤ E := by
    intro a ha
    apply Real.exp_le_exp.mpr
    have h3 : u ^ (3 / 10 : ℝ) ≤ u ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h3
    have : 0 ≤ u ^ (1 / 5 : ℝ) := Real.rpow_nonneg hu0.le _
    linarith
  have hHpos : 0 < H := by rw [hH]; exact Real.exp_pos _
  have hT1 : 2 * (K * Qv * Z) / H ≤ 2 * K * Z * u ^ 2 * E := by
    have e : Qv / H = Real.exp (-(3 * u - (u - u ^ (9 / 10 : ℝ)))) := by
      rw [hQ, hH, ← Real.exp_sub]; ring_nf
    have h2 := hexp_le (3 * u - (u - u ^ (9 / 10 : ℝ))) (by linarith)
    have h3 : 2 * K * Z * E ≤ 2 * K * Z * u ^ 2 * E := by
      have : 0 ≤ 2 * K * Z * E := by positivity
      calc 2 * K * Z * E = 2 * K * Z * E * 1 := by ring
        _ ≤ 2 * K * Z * E * u ^ 2 := mul_le_mul_of_nonneg_left hu1 this
        _ = 2 * K * Z * u ^ 2 * E := by ring
    calc 2 * (K * Qv * Z) / H = 2 * K * Z * (Qv / H) := by ring
      _ ≤ 2 * K * Z * E := by rw [e]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * K * Z * u ^ 2 * E := h3
  have hT2 : 4 * K * Qv * u ^ 2 / (1 + H ^ 2) ≤ 4 * K * u ^ 2 * E := by
    have hH2 : H ^ 2 ≤ 1 + H ^ 2 := by linarith
    have e : Qv / H ^ 2 = Real.exp (-(6 * u - (u - u ^ (9 / 10 : ℝ)))) := by
      rw [hQ, hH, sq, ← Real.exp_add, ← Real.exp_sub]; ring_nf
    have h2 := hexp_le (6 * u - (u - u ^ (9 / 10 : ℝ))) (by linarith)
    have hQ0 : 0 < Qv := by rw [hQ]; exact Real.exp_pos _
    calc 4 * K * Qv * u ^ 2 / (1 + H ^ 2) ≤ 4 * K * Qv * u ^ 2 / H ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hH2
      _ = 4 * K * u ^ 2 * (Qv / H ^ 2) := by ring
      _ ≤ 4 * K * u ^ 2 * E := by rw [e]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hT3 : π * K * Qv ^ (-η) * u ^ 2 = π * K * u ^ 2 * E := by
    have h1 : Qv ^ (-η) = Real.exp ((u - u ^ (9 / 10 : ℝ)) * (-η)) := by
      rw [hQ, ← Real.exp_mul]
    have h2 : (u - u ^ (9 / 10 : ℝ)) * η = u ^ (3 / 10 : ℝ) - u ^ (1 / 5 : ℝ) := by
      have a1 : u * u ^ (-(7 / 10 : ℝ)) = u ^ (3 / 10 : ℝ) := by
        rw [show u * u ^ (-(7 / 10 : ℝ)) = u ^ (1 : ℝ) * u ^ (-(7 / 10 : ℝ)) by
          rw [Real.rpow_one], ← Real.rpow_add hu0]; norm_num
      have a2 : u ^ (9 / 10 : ℝ) * u ^ (-(7 / 10 : ℝ)) = u ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hu0]; norm_num
      rw [hη, sub_mul, a1, a2]
    rw [h1, hE, show (u - u ^ (9 / 10 : ℝ)) * -η = -((u - u ^ (9 / 10 : ℝ)) * η) by ring, h2]
    ring
  have hpi : 1 / (2 * π) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hsum : 2 * (K * Qv * Z) / H + 4 * K * Qv * u ^ 2 / (1 + H ^ 2) +
      π * K * Qv ^ (-η) * u ^ 2 ≤ C * u ^ 2 * E := by
    rw [hT3, hC]
    have : 0 ≤ u ^ 2 * E := by positivity
    nlinarith
  have hs0 : 0 ≤ 2 * (K * Qv * Z) / H + 4 * K * Qv * u ^ 2 / (1 + H ^ 2) +
      π * K * Qv ^ (-η) * u ^ 2 := by
    have hQ0 : 0 < Qv := by rw [hQ]; exact Real.exp_pos _
    positivity
  calc _ ≤ 1 * (2 * (K * Qv * Z) / H + 4 * K * Qv * u ^ 2 / (1 + H ^ 2) +
        π * K * Qv ^ (-η) * u ^ 2) := mul_le_mul_of_nonneg_right hpi hs0
    _ ≤ C * u ^ 2 * E := by rw [one_mul]; exact hsum
    _ ≤ _ := hfin

/-- `eta <= ‖xi i + s‖` on the left and horizontal edges. -/
lemma edge_dist {ξ η H X : ℝ} {s : ℂ} (hη0 : 0 < η) (hη1 : η < 1) (hξ : |ξ| ≤ X ^ 2)
    (hH : X ^ 2 + 1 ≤ H) (h4 : s.re = -η ∨ |s.im| = H) : η ≤ ‖ξ * I + s‖ := by
  rcases h4 with h | h
  · calc η = |(ξ * I + s).re| := by simp [h, abs_of_pos hη0]
      _ ≤ ‖ξ * I + s‖ := Complex.abs_re_le_norm _
  · have e : (ξ * I + s).im = ξ + s.im := by simp
    have h5 : |s.im| - |ξ| ≤ |ξ + s.im| := by
      have := abs_sub_abs_le_abs_sub s.im (-ξ)
      rwa [abs_neg, sub_neg_eq_add, add_comm] at this
    calc η ≤ |s.im| - |ξ| := by rw [h]; linarith
      _ ≤ |(ξ * I + s).im| := by rw [e]; exact h5
      _ ≤ ‖ξ * I + s‖ := Complex.abs_im_le_norm _

/-- The contour step, moduli `(log X)^B`. -/
def VKCharOfLogDeriv (B : ℕ) (b : ℝ → ℝ) : Prop :=
  ZeroFreeStrip B → LogDerivStrip B → VKChar B b

/-- deduction.tex Lemma 4, Mellin inversion and the contour shift. -/
theorem vkCharOfLogDeriv (B : ℕ) (b : ℝ → ℝ) (hb : AdmB b) : VKCharOfLogDeriv B b := by
  intro hS hL
  obtain ⟨K, hK0, hK⟩ := bhat_bound hb
  set Z : ℝ := ‖-deriv riemannZeta ((2 : ℝ) : ℂ) / riemannZeta ((2 : ℝ) : ℂ)‖ with hZ
  set C : ℝ := 2 * K * Z + 4 * K + π * K + 1 with hC
  have hC0 : 0 < C := by positivity
  have hlog : Tendsto (fun X : ℝ => Real.log X) atTop atTop := Real.tendsto_log_atTop
  filter_upwards [hS, hL, hlog.eventually (ev_final C hC0),
    hlog.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2] with
    X hSX hLX hfin hu2 hX2
  intro d _ hd χ ξ hξ
  set u := Real.log (X : ℝ) with hu
  have hu0 : 0 < u := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXr : (2 : ℝ) ≤ X := hX2
  set η := u ^ (-(7 / 10 : ℝ)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hu0 _
  have hη1 : η < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  set H : ℝ := (X : ℝ) ^ 3 with hH
  have hX23 : (X : ℝ) ^ 2 + 1 ≤ H := by rw [hH]; nlinarith
  have hX2H : (X : ℝ) ^ 2 + H ≤ 2 * (X : ℝ) ^ 3 := by rw [hH]; nlinarith
  have hξH : |ξ| < H := by linarith
  have hQeq : Q X = Real.exp (u - u ^ (9 / 10 : ℝ)) := Q_eq_exp hX1
  have h9 : u ^ (9 / 10 : ℝ) ≤ u := by
    calc u ^ (9 / 10 : ℝ) ≤ u ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = u := Real.rpow_one u
  have hQ1 : 1 ≤ Q X := by rw [hQeq]; exact Real.one_le_exp (by linarith)
  have him : ∀ s : ℂ, |s.im| ≤ H → |(1 + ξ * I + s).im| ≤ 2 * (X : ℝ) ^ 3 := by
    intro s hs
    have e : (1 + ξ * I + s).im = ξ + s.im := by simp
    rw [e]
    calc |ξ + s.im| ≤ |ξ| + |s.im| := abs_add_le _ _
      _ ≤ (X : ℝ) ^ 2 + H := add_le_add hξ hs
      _ ≤ 2 * (X : ℝ) ^ 3 := hX2H
  have hnz : ∀ s : ℂ, -η ≤ s.re → s.re ≤ 1 → |s.im| ≤ H → (1 + ξ * I + s ≠ 1 ∨ χ ≠ 1) →
      χ.LFunction (1 + ξ * I + s) ≠ 0 := by
    intro s h1 h2 h3 h4
    have hre : (1 + ξ * I + s).re = 1 + s.re := by simp
    by_cases hw : 1 + ξ * I + s = 1
    · have hχ : χ ≠ 1 := h4.resolve_left (not_not.mpr hw)
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hw]; simp)
    · apply hSX d hd χ _ _ _ hw
      · rw [hre]; linarith
      · have := him s h3
        have : (0 : ℝ) ≤ (X : ℝ) ^ 3 := by positivity
        linarith
  have hFL : ∀ s : ℂ, -η ≤ s.re → s.re ≤ 1 → |s.im| ≤ H → (s.re = -η ∨ |s.im| = H) →
      ‖Fχ χ (1 + ξ * I + s)‖ ≤ u ^ 2 := by
    intro s h1 h2 h3 h4
    have hre : (1 + ξ * I + s).re = 1 + s.re := by simp
    rw [Fχ_norm_eq]
    apply hLX d hd χ _ (by rw [hre]; linarith) (by rw [hre]; linarith) (him s h3)
    rw [show 1 + ξ * I + s - 1 = ξ * I + s by ring]
    exact edge_dist hη0 hη1 hξ hX23 h4
  have hF2 : ∀ y : ℝ, ‖Fχ χ (1 + ξ * I + (1 + y * I))‖ ≤ Z := by
    intro y
    have hre : (1 + ξ * I + (1 + y * I)).re = 2 := by norm_num
    have := BombieriVinogradov.SiegelWalfisz.norm_neg_logDeriv_LFunction_le_zeta_re χ
      (s := 1 + ξ * I + (1 + y * I)) (by rw [hre]; norm_num)
    rw [hre] at this
    exact this
  have hest := contour_estimate hb hK0 hK X hQ1 χ ξ hη0 hη1 hξH (by positivity) (norm_nonneg _)
    hnz hFL hF2
  have hH1 : H = Real.exp (3 * u) := by
    rw [hH, hu, show (3 : ℝ) * Real.log X = Real.log ((X : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  exact hest.trans (final_asym hK0 (norm_nonneg _) hC hu2 hQeq hH1 hη hfin)

/-- Lemma 4's contour step for every admissible cutoff. -/
theorem vkCharOfLogDeriv_all (B : ℕ) : ∀ b, AdmB b → VKCharOfLogDeriv B b := vkCharOfLogDeriv B

end ShortKhale.Gen
