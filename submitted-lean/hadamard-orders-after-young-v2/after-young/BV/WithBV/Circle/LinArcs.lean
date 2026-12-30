/- Source: claude-lean-analytic, LinArcs.lean. -/
/-
Major arcs for the LinearForms circle integral: the integral over the major arcs
against `(∑ A q) · ∫ J`, given pointwise approximations on every arc.
-/
import WithBV.Circle.LinCircle

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov

namespace Young.Linear

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e
local notation "μ" => ArithmeticFunction.moebius

theorem norm_triple_sub (X Y Z X0 Y0 Z0 : ℂ) {η W : ℝ}
    (hX : ‖X - X0‖ ≤ η) (hY : ‖Y - Y0‖ ≤ η) (hZ : ‖Z - Z0‖ ≤ η)
    (bY : ‖Y‖ ≤ W) (bZ : ‖Z‖ ≤ W) (bX0 : ‖X0‖ ≤ W) (bY0 : ‖Y0‖ ≤ W) (hη : 0 ≤ η) :
    ‖X * Y * Z - X0 * Y0 * Z0‖ ≤ 3 * η * W ^ 2 := by
  have W0 : 0 ≤ W := (norm_nonneg _).trans bY
  have e : X * Y * Z - X0 * Y0 * Z0 =
      (X - X0) * Y * Z + X0 * (Y - Y0) * Z + X0 * Y0 * (Z - Z0) := by ring
  rw [e]
  have t1 : ‖(X - X0) * Y * Z‖ ≤ η * W * W := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hX bY (norm_nonneg _) hη) bZ (norm_nonneg _) (by positivity)
  have t2 : ‖X0 * (Y - Y0) * Z‖ ≤ W * η * W := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul bX0 hY (norm_nonneg _) W0) bZ (norm_nonneg _) (by positivity)
  have t3 : ‖X0 * Y0 * (Z - Z0)‖ ≤ W * W * η := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul bX0 bY0 (norm_nonneg _) W0) hZ (norm_nonneg _) (by positivity)
  calc _ ≤ ‖(X - X0) * Y * Z‖ + ‖X0 * (Y - Y0) * Z‖ + ‖X0 * Y0 * (Z - Z0)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ η * W * W + W * η * W + W * W * η := add_le_add (add_le_add t1 t2) t3
    _ = 3 * η * W ^ 2 := by ring

theorem star_mu_div (q : ℕ) (z : ℂ) :
    star ((μ q : ℂ) / (q.totient : ℂ) * z) = (μ q : ℂ) / (q.totient : ℂ) * star z := by
  rw [star_mul, star_div₀, star_intCast, star_natCast]; ring

theorem card_arcs_le (K : ℕ) :
    ∑ q ∈ Icc 1 K, (((range q).filter fun a => Nat.Coprime a q).card : ℝ) ≤ (K : ℝ) ^ 2 := by
  calc _ ≤ ∑ q ∈ Icc 1 K, (K : ℝ) := by
        refine sum_le_sum fun q hq => ?_
        have h1 := card_filter_le (range q) fun a => Nat.Coprime a q
        rw [card_range] at h1
        exact_mod_cast h1.trans (mem_Icc.mp hq).2
    _ = (K : ℝ) ^ 2 := by simp [Nat.card_Icc]; ring

/-- The major arcs, given approximations on each arc. -/
theorem major_approx {lo1 hi1 lo2 hi2 M N : ℕ} {Q η W : ℝ} (hQ : 1 ≤ Q)
    (hQN : 2 * Q ^ 3 < (N : ℝ)) (hη : 0 ≤ η)
    (approx : ∀ q ∈ Icc 1 ⌊Q⌋₊, ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∀ β : ℝ, |β| ≤ Q / N →
        ‖F lo1 hi1 ((a : ℝ) / q + β) - kappa a q * V lo1 hi1 β‖ ≤ η ∧
        ‖F lo2 hi2 (2 * ((a : ℝ) / q + β)) - kappa2 a q * V lo2 hi2 (2 * β)‖ ≤ η ∧
        ‖S M ((a : ℝ) / q + β) - (μ q : ℂ) / (q.totient : ℂ) * v M β‖ ≤ η ∧
        ‖F lo2 hi2 (2 * ((a : ℝ) / q + β))‖ ≤ W ∧ ‖S M ((a : ℝ) / q + β)‖ ≤ W ∧
        ‖kappa a q * V lo1 hi1 β‖ ≤ W ∧ ‖kappa2 a q * V lo2 hi2 (2 * β)‖ ≤ W) :
    ‖(∫ α in majorArcs N Q, G lo1 hi1 lo2 hi2 M α) -
        (∑ q ∈ Icc 1 ⌊Q⌋₊, A q) * ∫ β in (-(Q / N))..(Q / N), J lo1 hi1 lo2 hi2 M β‖ ≤
      Q ^ 2 * (2 * (Q / N) * (3 * η * W ^ 2)) := by
  have Npos : (0 : ℝ) < N := by
    have h3 : (0:ℝ) < 2 * Q ^ 3 := by positivity
    linarith
  have δ0 : 0 ≤ Q / N := by positivity
  rw [integral_majorArcs_eq_sum hQ hQN (continuous_G _ _ _ _ _) (G_add_one _ _ _ _ _)]
  -- the model as a double sum of integrals
  have model : (∑ q ∈ Icc 1 ⌊Q⌋₊, A q) * ∫ β in (-(Q / N))..(Q / N), J lo1 hi1 lo2 hi2 M β =
      ∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-(Q / N))..(Q / N), kappa a q * V lo1 hi1 β * (kappa2 a q * V lo2 hi2 (2 * β)) *
          star ((μ q : ℂ) / (q.totient : ℂ) * v M β) * ee (2 * ((a : ℝ) / q + β)) := by
    rw [sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [A, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ => ?_
    simp only [J]
    rw [star_mu_div, show 2 * ((a : ℝ) / q + β) = 2 * ((a : ℝ) / q) + 2 * β by ring, e_add]
    ring
  rw [model, ← sum_sub_distrib]
  have arc : ∀ q ∈ Icc 1 ⌊Q⌋₊, ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ‖(∫ β in (-(Q / N))..(Q / N), G lo1 hi1 lo2 hi2 M ((a : ℝ) / q + β)) -
        ∫ β in (-(Q / N))..(Q / N), kappa a q * V lo1 hi1 β * (kappa2 a q * V lo2 hi2 (2 * β)) *
          star ((μ q : ℂ) / (q.totient : ℂ) * v M β) * ee (2 * ((a : ℝ) / q + β))‖ ≤
        2 * (Q / N) * (3 * η * W ^ 2) := by
    intro q hq a ha
    have c1 : Continuous fun β : ℝ => G lo1 hi1 lo2 hi2 M ((a : ℝ) / q + β) :=
      (continuous_G lo1 hi1 lo2 hi2 M).comp (continuous_const.add continuous_id)
    have c2 : Continuous fun β : ℝ => kappa a q * V lo1 hi1 β * (kappa2 a q * V lo2 hi2 (2 * β)) *
        star ((μ q : ℂ) / (q.totient : ℂ) * v M β) * ee (2 * ((a : ℝ) / q + β)) := by
      have := continuous_V lo1 hi1; have := continuous_v M; have := continuous_e
      have : Continuous fun β : ℝ => V lo2 hi2 (2 * β) := (continuous_V lo2 hi2).comp (by fun_prop)
      fun_prop
    rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    have bd : ∀ β ∈ Set.uIoc (-(Q / N)) (Q / N),
        ‖G lo1 hi1 lo2 hi2 M ((a : ℝ) / q + β) -
          kappa a q * V lo1 hi1 β * (kappa2 a q * V lo2 hi2 (2 * β)) *
            star ((μ q : ℂ) / (q.totient : ℂ) * v M β) * ee (2 * ((a : ℝ) / q + β))‖ ≤
          3 * η * W ^ 2 := by
      intro β hβ
      rw [Set.uIoc_of_le (by linarith)] at hβ
      have hb : |β| ≤ Q / N := abs_le.mpr ⟨hβ.1.le, hβ.2⟩
      obtain ⟨a1, a2, a3, b2, b3, c1, c2⟩ := approx q hq a ha β hb
      unfold G
      rw [← sub_mul, norm_mul, norm_e, mul_one]
      apply norm_triple_sub _ _ _ _ _ _ a1 a2 _ b2 _ c1 c2 hη
      · rw [← star_sub, norm_star]; exact a3
      · rw [norm_star]; exact b3
    have := intervalIntegral.norm_integral_le_of_norm_le_const bd
    rw [show Q / N - -(Q / N) = 2 * (Q / N) by ring, abs_of_nonneg (by positivity)] at this
    linarith
  calc _ ≤ ∑ q ∈ Icc 1 ⌊Q⌋₊, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        2 * (Q / N) * (3 * η * W ^ 2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
        rw [← sum_sub_distrib]
        exact (norm_sum_le _ _).trans (sum_le_sum fun a ha => arc q hq a ha)
    _ = (∑ q ∈ Icc 1 ⌊Q⌋₊, (((range q).filter fun a => Nat.Coprime a q).card : ℝ)) *
          (2 * (Q / N) * (3 * η * W ^ 2)) := by
        rw [sum_mul]; refine sum_congr rfl fun q _ => ?_; rw [sum_const, nsmul_eq_mul]
    _ ≤ (⌊Q⌋₊ : ℝ) ^ 2 * (2 * (Q / N) * (3 * η * W ^ 2)) :=
        mul_le_mul_of_nonneg_right (card_arcs_le _) (by positivity)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := Nat.floor_le (by linarith : (0:ℝ) ≤ Q)
        exact pow_le_pow_left₀ (by positivity) this 2

end

end Young.Linear
