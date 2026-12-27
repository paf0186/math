/- Source: claude-lean-analytic, Young/Explicit3/MajorW.lean. -/
/-
The weighted major-arc integral: `∫_{𝔐} A(α) B(2α) conj(C(α)) e(2α)` against the singular
series times the weighted singular integral, from `major_approx` (LinArcs.lean) applied to
each sharp sum `S m` of the Abel decomposition of `C`; and the main term, the box count.
-/
import WithBV.Explicit3.ArcApprox
import WithBV.Circle.LinArcs

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov

namespace Young.Explicit3

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e
local notation "μ" => ArithmeticFunction.moebius

open Young.Linear in
/-- The approximation hypotheses of `major_approx` at the sharp sum `S M`. -/
def ArcHyp (lo1 hi1 lo2 hi2 M N : ℕ) (Q η W : ℝ) : Prop :=
  ∀ q ∈ Icc 1 ⌊Q⌋₊, ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ∀ β : ℝ, |β| ≤ Q / N →
      ‖F lo1 hi1 ((a : ℝ) / q + β) - kappa a q * V lo1 hi1 β‖ ≤ η ∧
      ‖F lo2 hi2 (2 * ((a : ℝ) / q + β)) - kappa2 a q * V lo2 hi2 (2 * β)‖ ≤ η ∧
      ‖S M ((a : ℝ) / q + β) - (μ q : ℂ) / (q.totient : ℂ) * v M β‖ ≤ η ∧
      ‖F lo2 hi2 (2 * ((a : ℝ) / q + β))‖ ≤ W ∧ ‖S M ((a : ℝ) / q + β)‖ ≤ W ∧
      ‖kappa a q * V lo1 hi1 β‖ ≤ W ∧ ‖kappa2 a q * V lo2 hi2 (2 * β)‖ ≤ W

theorem Gw_continuous (lo1 hi1 lo2 hi2 : ℕ) (Y : ℝ) : Continuous (Gw lo1 hi1 lo2 hi2 Y) := by
  have : Gw lo1 hi1 lo2 hi2 Y = fun α => Gw lo1 hi1 lo2 hi2 Y α := rfl
  by_cases hY : 0 < Y
  · have e : Gw lo1 hi1 lo2 hi2 Y = fun α =>
        ∑ m ∈ range (⌊32 * Y⌋₊ + 1), (cw Y m : ℂ) * Young.Linear.G lo1 hi1 lo2 hi2 m α := by
      funext α; exact Gw_eq hY _ _ _ _ α
    rw [e]
    have := fun m => Young.Linear.continuous_G lo1 hi1 lo2 hi2 m
    fun_prop
  · unfold Gw Csum
    have := Young.Linear.F_continuous lo1 hi1
    have : Continuous fun α : ℝ => Young.Linear.F lo2 hi2 (2 * α) :=
      (Young.Linear.F_continuous lo2 hi2).comp (by fun_prop)
    have := continuous_e
    fun_prop

/-- The weighted major arcs: error at most `22` times that of `major_approx`. -/
theorem major_weighted {lo1 hi1 lo2 hi2 N : ℕ} {Y Q η W : ℝ} (hY : 7 ≤ Y) (hQ : 1 ≤ Q)
    (hQN : 2 * Q ^ 3 < (N : ℝ)) (hη : 0 ≤ η)
    (approx : ∀ m : ℕ, 4 * Y - 1 < m → (m : ℝ) < 32 * Y → ArcHyp lo1 hi1 lo2 hi2 m N Q η W) :
    ‖(∫ α in majorArcs N Q, Gw lo1 hi1 lo2 hi2 Y α) -
        (∑ q ∈ Icc 1 ⌊Q⌋₊, Young.Linear.A q) *
          ∑ m ∈ range (⌊32 * Y⌋₊ + 1), (cw Y m : ℂ) *
            ∫ β in (-(Q / N))..(Q / N), Young.Linear.J lo1 hi1 lo2 hi2 m β‖ ≤
      22 * (Q ^ 2 * (2 * (Q / N) * (3 * η * W ^ 2))) := by
  have Y0 : 0 < Y := by linarith
  set K := ⌊32 * Y⌋₊
  set E := Q ^ 2 * (2 * (Q / N) * (3 * η * W ^ 2))
  have Npos : (0 : ℝ) < N := by have : (0 : ℝ) < 2 * Q ^ 3 := by positivity
                                linarith
  have E0 : 0 ≤ E := by positivity
  have ion : ∀ m, IntegrableOn (Young.Linear.G lo1 hi1 lo2 hi2 m) (majorArcs N Q) volume :=
    fun m => ((Young.Linear.continuous_G lo1 hi1 lo2 hi2 m).integrableOn_Icc (a := 0) (b := 1)).mono_set
      (majorArcs_subset_Icc N Q)
  have split : ∫ α in majorArcs N Q, Gw lo1 hi1 lo2 hi2 Y α =
      ∑ m ∈ range (K + 1), (cw Y m : ℂ) * ∫ α in majorArcs N Q, Young.Linear.G lo1 hi1 lo2 hi2 m α := by
    simp_rw [Gw_eq Y0]
    rw [integral_finset_sum _ (fun m _ => (ion m).const_mul _)]
    refine sum_congr rfl fun m _ => ?_
    exact integral_const_mul _ _
  rw [split, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have each : ∀ m ∈ range (K + 1),
      ‖(cw Y m : ℂ) * (∫ α in majorArcs N Q, Young.Linear.G lo1 hi1 lo2 hi2 m α) -
        (∑ q ∈ Icc 1 ⌊Q⌋₊, Young.Linear.A q) *
          ((cw Y m : ℂ) * ∫ β in (-(Q / N))..(Q / N), Young.Linear.J lo1 hi1 lo2 hi2 m β)‖ ≤
        |cw Y m| * E := by
    intro m _
    by_cases hm : 4 * Y - 1 < m ∧ (m : ℝ) < 32 * Y
    · have h := Young.Linear.major_approx hQ hQN hη (approx m hm.1 hm.2)
      rw [show (cw Y m : ℂ) * (∫ α in majorArcs N Q, Young.Linear.G lo1 hi1 lo2 hi2 m α) -
          (∑ q ∈ Icc 1 ⌊Q⌋₊, Young.Linear.A q) *
            ((cw Y m : ℂ) * ∫ β in (-(Q / N))..(Q / N), Young.Linear.J lo1 hi1 lo2 hi2 m β) =
          (cw Y m : ℂ) * ((∫ α in majorArcs N Q, Young.Linear.G lo1 hi1 lo2 hi2 m α) -
            (∑ q ∈ Icc 1 ⌊Q⌋₊, Young.Linear.A q) *
              ∫ β in (-(Q / N))..(Q / N), Young.Linear.J lo1 hi1 lo2 hi2 m β) by ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    · rw [cw_zero_of Y0 hm]; simp
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_abs_cw_le hY K) E0

/-- The weighted model over a full period counts the box, when `w = 1` at every
`n₁ + 2n₂ + 2` of the box. -/
theorem model_full {lo1 hi1 lo2 hi2 : ℕ} {Y : ℝ} (hY : 0 < Y)
    (hbox : ∀ n1 ∈ Ioc lo1 hi1, ∀ n2 ∈ Ioc lo2 hi2,
      8 * Y ≤ ((n1 + 2 * n2 + 2 : ℕ) : ℝ) ∧ ((n1 + 2 * n2 + 2 : ℕ) : ℝ) ≤ 16 * Y) :
    ∑ m ∈ range (⌊32 * Y⌋₊ + 1), (cw Y m : ℂ) *
        ∫ β in (-(1/2 : ℝ))..(1/2), Young.Linear.J lo1 hi1 lo2 hi2 m β =
      (((hi1 - lo1) * (hi2 - lo2) : ℕ) : ℂ) := by
  set K := ⌊32 * Y⌋₊
  simp_rw [J_full_gen, mul_sum]
  rw [sum_comm]
  have hK : wt Y (K + 1 : ℕ) = 0 := by
    refine wt_high hY ?_
    have := Nat.lt_floor_add_one (32 * Y)
    push_cast; linarith
  have inner : ∀ n1 ∈ Ioc lo1 hi1, ∑ m ∈ range (K + 1), ∑ n2 ∈ Ioc lo2 hi2,
      (cw Y m : ℂ) * (if n1 + 2 * n2 + 2 ≤ m then (1 : ℂ) else 0) = ((hi2 - lo2 : ℕ) : ℂ) := by
    intro n1 h1
    rw [sum_comm]
    have each : ∀ n2 ∈ Ioc lo2 hi2, ∑ m ∈ range (K + 1),
        (cw Y m : ℂ) * (if n1 + 2 * n2 + 2 ≤ m then (1 : ℂ) else 0) = 1 := by
      intro n2 h2
      obtain ⟨b1, b2⟩ := hbox n1 h1 n2 h2
      have kK : n1 + 2 * n2 + 2 ≤ K := by
        apply Nat.le_floor; linarith
      have := sum_cw_ge (Y := Y) (k := n1 + 2 * n2 + 2) (by omega) kK hK
      rw [wt_one hY b1 b2] at this
      have e : ∀ m ∈ range (K + 1), (cw Y m : ℂ) * (if n1 + 2 * n2 + 2 ≤ m then (1 : ℂ) else 0) =
          ((if n1 + 2 * n2 + 2 ≤ m then cw Y m else 0 : ℝ) : ℂ) := by
        intro m _; split_ifs <;> simp
      rw [sum_congr rfl e, ← Complex.ofReal_sum, this]; simp
    rw [sum_congr rfl each]; simp
  rw [sum_congr rfl inner]; simp [Nat.card_Ioc]

/-- The weighted model on `|β| ≤ δ` against the full period. -/
theorem model_tail {lo1 hi1 lo2 hi2 : ℕ} {Y δ : ℝ} (hY : 7 ≤ Y) (h1 : lo1 ≤ hi1) (h2 : lo2 ≤ hi2)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ‖∑ m ∈ range (⌊32 * Y⌋₊ + 1), (cw Y m : ℂ) *
        ((∫ β in (-δ)..δ, Young.Linear.J lo1 hi1 lo2 hi2 m β) -
          ∫ β in (-(1/2 : ℝ))..(1/2), Young.Linear.J lo1 hi1 lo2 hi2 m β)‖ ≤
      22 * ((((hi2 - lo2 : ℕ) : ℝ) + 32 * Y + 1) / (2 * δ)) := by
  have Y0 : 0 < Y := by linarith
  refine (norm_sum_le _ _).trans ?_
  have each : ∀ m ∈ range (⌊32 * Y⌋₊ + 1), ‖(cw Y m : ℂ) *
      ((∫ β in (-δ)..δ, Young.Linear.J lo1 hi1 lo2 hi2 m β) -
        ∫ β in (-(1/2 : ℝ))..(1/2), Young.Linear.J lo1 hi1 lo2 hi2 m β)‖ ≤
      |cw Y m| * ((((hi2 - lo2 : ℕ) : ℝ) + 32 * Y + 1) / (2 * δ)) := by
    intro m _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hm : 4 * Y - 1 < m ∧ (m : ℝ) < 32 * Y
    · refine mul_le_mul_of_nonneg_left ((Young.Linear.J_tail h1 h2 hδ0 hδ).trans ?_) (abs_nonneg _)
      have : ((m + 1 : ℕ) : ℝ) ≤ 32 * Y + 1 := by push_cast; linarith [hm.2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [cw_zero_of Y0 hm]; simp
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_abs_cw_le hY _) (by positivity)

end

end Young.Explicit3
