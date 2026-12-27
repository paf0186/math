/- Source: claude-lean-analytic, LinCircle.lean. -/
/-
The circle integral for p3 = p1 + 2 p2 + 2: its value as a weighted count,
the comparison with `Young.small`, and the minor arc bound.
-/
import WithBV.Circle.LinSing
import WithBV.Circle.VinogradovThreePrimes
import Young.Box

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov

namespace Young.Linear

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

/-- The circle integrand. -/
def G (lo1 hi1 lo2 hi2 M : ℕ) (α : ℝ) : ℂ :=
  F lo1 hi1 α * F lo2 hi2 (2 * α) * star (S M α) * ee (2 * α)

theorem continuous_G (lo1 hi1 lo2 hi2 M : ℕ) : Continuous (G lo1 hi1 lo2 hi2 M) := by
  unfold G
  have := F_continuous lo1 hi1; have := S_continuous M; have := continuous_e
  have : Continuous fun α : ℝ => F lo2 hi2 (2 * α) := (F_continuous lo2 hi2).comp (by fun_prop)
  fun_prop

theorem G_add_one (lo1 hi1 lo2 hi2 M : ℕ) (α : ℝ) :
    G lo1 hi1 lo2 hi2 M (α + 1) = G lo1 hi1 lo2 hi2 M α := by
  unfold G
  rw [F_add_one, S_add_one, show 2 * (α + 1) = 2 * α + 1 + 1 by ring, F_add_one, F_add_one,
    show 2 * α + 1 + 1 = 2 * α + ((2 : ℤ) : ℝ) by push_cast; ring, e_int_mul_period]

/-- The circle integral as a weighted count. -/
theorem integral_G (lo1 hi1 lo2 hi2 M : ℕ) :
    ∫ α in (0 : ℝ)..1, G lo1 hi1 lo2 hi2 M α =
      ∑ p1 ∈ P1 lo1 hi1, ∑ p2 ∈ P1 lo2 hi2, ∑ p3 ∈ primesUpTo M,
        ((Real.log p1 * Real.log p2 * Real.log p3 : ℝ) : ℂ) *
          (if p3 = p1 + 2 * p2 + 2 then 1 else 0) := by
  have expand : ∀ α : ℝ, G lo1 hi1 lo2 hi2 M α =
      ∑ p1 ∈ P1 lo1 hi1, ∑ p2 ∈ P1 lo2 hi2, ∑ p3 ∈ primesUpTo M,
        ((Real.log p1 * Real.log p2 * Real.log p3 : ℝ) : ℂ) *
          ee ((((p1 + 2 * p2 + 2 : ℕ) : ℤ) - (p3 : ℤ) : ℤ) * α) := by
    intro α
    unfold G F
    rw [S_star, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun p1 _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun p2 _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p3 _ => ?_
    have : ee ((((p1 + 2 * p2 + 2 : ℕ) : ℤ) - (p3 : ℤ) : ℤ) * α) =
        ee ((p1 : ℝ) * α) * ee ((p2 : ℝ) * (2 * α)) * ee (-(p3 : ℝ) * α) * ee (2 * α) := by
      rw [← e_add, ← e_add, ← e_add]; congr 1; push_cast; ring
    rw [this]; push_cast; ring
  simp_rw [expand]
  have ii : ∀ (c : ℂ) (k : ℤ), IntervalIntegrable (fun α : ℝ => c * ee ((k : ℝ) * α)) volume 0 1 :=
    fun c k => by apply Continuous.intervalIntegrable; have := continuous_e; fun_prop
  rw [integral_finsetSum (fun p1 _ => by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop)]
  refine sum_congr rfl fun p1 _ => ?_
  rw [integral_finsetSum (fun p2 _ => by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop)]
  refine sum_congr rfl fun p2 _ => ?_
  rw [integral_finsetSum (fun p3 _ => ii _ _)]
  refine sum_congr rfl fun p3 _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_e_mul_intCast]
  congr 1
  by_cases h : p3 = p1 + 2 * p2 + 2
  · subst h; simp
  · rw [if_neg (by omega), if_neg h]

/-- Pairs with a prime third value. -/
def pairs (lo1 hi1 lo2 hi2 M : ℕ) : Finset (ℕ × ℕ) :=
  (P1 lo1 hi1 ×ˢ P1 lo2 hi2).filter fun z => (z.1 + 2 * z.2 + 2).Prime ∧ z.1 + 2 * z.2 + 2 ≤ M

theorem re_integral_G_le {lo1 hi1 lo2 hi2 M : ℕ} (h1 : hi1 ≤ M) (h2 : hi2 ≤ M) (hM : 1 ≤ M) :
    (∫ α in (0 : ℝ)..1, G lo1 hi1 lo2 hi2 M α).re ≤
      Real.log M ^ 3 * ((pairs lo1 hi1 lo2 hi2 M).card : ℝ) := by
  rw [integral_G]
  have L0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have inner : ∀ p1 ∈ P1 lo1 hi1, ∀ p2 ∈ P1 lo2 hi2,
      (∑ p3 ∈ primesUpTo M, ((Real.log p1 * Real.log p2 * Real.log p3 : ℝ) : ℂ) *
          (if p3 = p1 + 2 * p2 + 2 then 1 else 0)).re ≤
        Real.log M ^ 3 * (if (p1 + 2 * p2 + 2).Prime ∧ p1 + 2 * p2 + 2 ≤ M then 1 else 0) := by
    intro p1 hp1 p2 hp2
    have lp : ∀ p lo hi, p ∈ P1 lo hi → hi ≤ M → 0 ≤ Real.log p ∧ Real.log p ≤ Real.log M := by
      intro p lo hi hp hh
      obtain ⟨hi', pr, _⟩ := by simpa [P1] using hp
      refine ⟨Real.log_natCast_nonneg p, Real.log_le_log (by exact_mod_cast pr.pos) ?_⟩
      exact_mod_cast hi'.2.trans hh
    obtain ⟨a0, a1⟩ := lp p1 lo1 hi1 hp1 h1
    obtain ⟨b0, b1⟩ := lp p2 lo2 hi2 hp2 h2
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq']
    split_ifs with hm hc hc
    · simp only [Complex.ofReal_re, mul_one]
      have hp := (mem_filter.mp hm).2
      have hle : Real.log ((p1 + 2 * p2 + 2 : ℕ) : ℝ) ≤ Real.log M :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hc.2)
      have : Real.log p1 * Real.log p2 ≤ Real.log M * Real.log M := mul_le_mul a1 b1 b0 L0
      have c0 : 0 ≤ Real.log ((p1 + 2 * p2 + 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      calc Real.log p1 * Real.log p2 * Real.log ((p1 + 2 * p2 + 2 : ℕ) : ℝ)
          ≤ (Real.log M * Real.log M) * Real.log M := mul_le_mul this hle c0 (by positivity)
        _ = _ := by ring
    · exfalso; apply hc
      obtain ⟨hr, hp⟩ := mem_filter.mp hm
      exact ⟨hp, by have := mem_range.mp hr; omega⟩
    · simp; positivity
    · simp
  rw [Complex.re_sum]
  calc _ ≤ ∑ p1 ∈ P1 lo1 hi1, ∑ p2 ∈ P1 lo2 hi2,
        Real.log M ^ 3 * (if (p1 + 2 * p2 + 2).Prime ∧ p1 + 2 * p2 + 2 ≤ M then 1 else 0) := by
        refine sum_le_sum fun p1 hp1 => ?_
        rw [Complex.re_sum]
        exact sum_le_sum fun p2 hp2 => inner p1 hp1 p2 hp2
    _ = _ := by
        simp_rw [← mul_sum]
        congr 1
        rw [pairs, card_filter, sum_product]
        push_cast
        rfl

theorem pairs_le_small {Y : ℕ} (hY : 1 ≤ Y) (M : ℕ) :
    (pairs (2 * Y - 2) (4 * Y - 1) (4 * Y - 2) (6 * Y - 1) M).card ≤ (Young.small Y).card := by
  apply card_le_card_of_injOn (fun z => ((z.1 + 1) / 2, (z.2 + 1) / 2))
  · intro z hz
    simp only [pairs, P1, mem_coe, mem_filter, mem_product, mem_Ioc] at hz
    obtain ⟨⟨⟨⟨a1, a2⟩, pr1, m1⟩, ⟨⟨b1, b2⟩, pr2, m2⟩⟩, pr3, _⟩ := hz
    simp only [Young.small, mem_coe, mem_filter, mem_product, mem_Icc, Nat.odd_iff]
    have e1 : 2 * ((z.1 + 1) / 2) - 1 = z.1 := by omega
    have e2 : 2 * ((z.2 + 1) / 2) - 1 = z.2 := by omega
    have e3 : 2 * ((z.1 + 1) / 2 + 2 * ((z.2 + 1) / 2)) - 1 = z.1 + 2 * z.2 + 2 := by omega
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega, ?_, ?_, ?_⟩
    · rw [e1]; exact pr1
    · rw [e2]; exact pr2
    · rw [e3]; exact pr3
  · intro z hz w hw h
    simp only [pairs, P1, mem_coe, mem_filter, mem_product, mem_Ioc] at hz hw
    simp only [Prod.mk.injEq] at h
    ext <;> omega

theorem parseval_F (lo hi k : ℕ) (hk : 1 ≤ k) :
    ∫ α in (0 : ℝ)..1, ‖F lo hi ((k : ℝ) * α)‖ ^ 2 = ∑ p ∈ P1 lo hi, Real.log p ^ 2 := by
  have p := parseval_gen (P1 lo hi) (fun p => Real.log p) hk
  have eqf : (fun α : ℝ => ‖F lo hi ((k : ℝ) * α)‖ ^ 2) = fun α =>
      Complex.reCLM ((∑ n ∈ P1 lo hi, ((Real.log n : ℝ) : ℂ) * ee ((k : ℝ) * n * α)) *
        star (∑ n ∈ P1 lo hi, ((Real.log n : ℝ) : ℂ) * ee ((k : ℝ) * n * α))) := by
    funext α
    have : ∑ n ∈ P1 lo hi, ((Real.log n : ℝ) : ℂ) * ee ((k : ℝ) * n * α) = F lo hi ((k : ℝ) * α) := by
      unfold F; refine sum_congr rfl fun n _ => ?_; congr 1; congr 1; ring
    rw [this, norm_sq_eq_re]; rfl
  rw [eqf, ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop), p]
  simp only [Complex.reCLM_apply]
  rw [Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  norm_cast

theorem minor_bound (lo1 hi1 lo2 hi2 M N : ℕ) (Q Ssup : ℝ) (hS0 : 0 ≤ Ssup)
    (h : ∀ α ∈ minorArcs N Q, ‖S M α‖ ≤ Ssup) :
    ‖∫ α in minorArcs N Q, G lo1 hi1 lo2 hi2 M α‖ ≤
      Ssup * ((∑ p ∈ P1 lo1 hi1, Real.log p ^ 2 + ∑ p ∈ P1 lo2 hi2, Real.log p ^ 2) / 2) := by
  set g : ℝ → ℝ := fun α => Ssup * ((‖F lo1 hi1 α‖ ^ 2 + ‖F lo2 hi2 (2 * α)‖ ^ 2) / 2)
  have gc : Continuous g := by
    have := F_continuous lo1 hi1
    have : Continuous fun α : ℝ => F lo2 hi2 (2 * α) := (F_continuous lo2 hi2).comp (by fun_prop)
    fun_prop
  have sub : minorArcs N Q ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset
  have meas := measurableSet_minorArcs N Q
  have Gc := continuous_G lo1 hi1 lo2 hi2 M
  calc _ ≤ ∫ α in minorArcs N Q, ‖G lo1 hi1 lo2 hi2 M α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in minorArcs N Q, g α := by
        apply setIntegral_mono_on (Gc.norm.integrableOn_Icc.mono_set sub)
          (gc.integrableOn_Icc.mono_set sub) meas
        intro α hα
        simp only [G, g, norm_mul, norm_star, norm_e, mul_one]
        have hs := h α hα
        have c : ‖F lo1 hi1 α‖ * ‖F lo2 hi2 (2 * α)‖ ≤
            (‖F lo1 hi1 α‖ ^ 2 + ‖F lo2 hi2 (2 * α)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖F lo1 hi1 α‖ - ‖F lo2 hi2 (2 * α)‖)]
        calc ‖F lo1 hi1 α‖ * ‖F lo2 hi2 (2 * α)‖ * ‖S M α‖
            ≤ ((‖F lo1 hi1 α‖ ^ 2 + ‖F lo2 hi2 (2 * α)‖ ^ 2) / 2) * Ssup :=
              mul_le_mul c hs (norm_nonneg _) (by positivity)
          _ = _ := by ring
    _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, g α := by
        apply setIntegral_mono_set gc.integrableOn_Icc
        · exact Filter.Eventually.of_forall fun α => by positivity
        · exact Filter.Eventually.of_forall sub
    _ = ∫ α in (0 : ℝ)..1, g α := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
    _ = _ := by
        simp only [g]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
          intervalIntegral.integral_add (by
            apply Continuous.intervalIntegrable; have := F_continuous lo1 hi1; fun_prop) (by
            apply Continuous.intervalIntegrable
            have : Continuous fun α : ℝ => F lo2 hi2 (2 * α) :=
              (F_continuous lo2 hi2).comp (by fun_prop)
            fun_prop)]
        have p1 := parseval_F lo1 hi1 1 le_rfl
        have p2 := parseval_F lo2 hi2 2 (by norm_num)
        simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at p1 p2
        rw [p1, p2]

end

end Young.Linear
