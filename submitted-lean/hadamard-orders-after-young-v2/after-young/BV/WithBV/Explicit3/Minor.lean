/- Source: claude-lean-analytic, Young/Explicit3/Minor.lean. -/
/-
smaller-full.tex, Appendix A, outside the central arcs: the minor-arc integral of the weighted
integrand, from the sup bound for `C` (`norm_Csum_off_arc`), the sharper estimate (`sharper`)
and Parseval.
-/
import WithBV.Explicit3.Count
import WithBV.Explicit3.Sharper

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov Young.Linear

namespace Young.Explicit3

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

/-- A point of the minor arcs `𝔪(N, Q)` is off the arcs of level `T` when `T ≤ Q`,
`T/Y ≤ Q/N` and `T² < Y`. -/
theorem not_arc_of_minor {N T : ℕ} {Q Y α : ℝ} (hTQ : (T : ℝ) ≤ Q) (hrad : (T : ℝ) / Y ≤ Q / N)
    (hTY : (T : ℝ) ^ 2 < Y) (hα : α ∈ minorArcs N Q) : α ∉ Arc T Y := by
  rintro ⟨q, q1, qT, b, hb⟩
  have hI : α ∈ Set.Icc (0 : ℝ) 1 := hα.1
  apply hα.2
  refine ⟨hI, ?_⟩
  have Y0 : 0 < Y := lt_of_le_of_lt (sq_nonneg _) hTY
  set x : ℚ := Rat.divInt b q
  have hx : (x : ℝ) = (b : ℝ) / q := by
    unfold x; rw [Rat.divInt_eq_div]; push_cast; rfl
  have hxd : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by rw [Rat.cast_def]
  have d1 : 1 ≤ x.den := x.den_pos
  have dq : x.den ≤ q := by
    have h := Rat.den_dvd b q
    have : (x.den : ℤ) ≤ q := Int.le_of_dvd (by exact_mod_cast q1) h
    exact_mod_cast this
  have dpos : (0 : ℝ) < x.den := by exact_mod_cast d1
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_trans q1 qT)
  have dT : (x.den : ℝ) ≤ T := by exact_mod_cast le_trans dq qT
  have small : (T : ℝ) / Y < 1 / x.den := by
    rw [div_lt_div_iff₀ Y0 dpos]; nlinarith
  rw [← hx, hxd] at hb
  have hb' := abs_le.mp hb
  have n0 : 0 ≤ x.num := by
    by_contra h; push_neg at h
    have : (x.num : ℝ) ≤ -1 := by exact_mod_cast (by omega : x.num ≤ -1)
    have : (x.num : ℝ) / x.den ≤ -1 / x.den := div_le_div_of_nonneg_right this dpos.le
    have : -1 / (x.den : ℝ) = -(1 / x.den) := by ring
    linarith [hI.1, hb'.1]
  have nd : x.num ≤ x.den := by
    by_contra h; push_neg at h
    have : (x.den : ℝ) + 1 ≤ x.num := by exact_mod_cast (by omega : (x.den : ℤ) + 1 ≤ x.num)
    have : ((x.den : ℝ) + 1) / x.den ≤ (x.num : ℝ) / x.den := div_le_div_of_nonneg_right this dpos.le
    have : ((x.den : ℝ) + 1) / x.den = 1 + 1 / x.den := by field_simp
    linarith [hI.2, hb'.2]
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, mem_filter, mem_range, mem_Icc]
  refine ⟨x.den, ⟨d1, Nat.le_floor (by linarith)⟩, x.num.toNat, ⟨by omega, ?_⟩, ?_⟩
  · have e : x.num.toNat = x.num.natAbs := by omega
    rw [e]; exact x.reduced
  · have : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg n0
    rw [this]
    linarith [hb, hrad]

theorem integral_comp_two {g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (hi : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    ∫ α in (0 : ℝ)..1, g (2 * α) = ∫ α in (0 : ℝ)..1, g α := by
  rw [intervalIntegral.integral_comp_mul_left (f := g) (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [show (2 : ℝ) * 0 = 0 by ring, show (2 : ℝ) * 1 = 2 by ring, smul_eq_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2)]
  have := hg.intervalIntegral_add_eq 1 0
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num] at this
  rw [this]; ring

theorem two_mul_mem_arc {T : ℕ} {Y α : ℝ} (hY : 0 < Y) (h : α ∈ Arc T Y) :
    2 * α ∈ Arc (2 * T) Y := by
  obtain ⟨q, q1, qT, b, hb⟩ := h
  refine ⟨q, q1, by omega, 2 * b, ?_⟩
  have e : 2 * α - ((2 * b : ℤ) : ℝ) / q = 2 * (α - b / q) := by push_cast; ring
  rw [e, abs_mul, abs_two]
  calc 2 * |α - b / q| ≤ 2 * ((T : ℝ) / Y) := by linarith
    _ = ((2 * T : ℕ) : ℝ) / Y := by push_cast; ring

theorem neg_not_arc {T : ℕ} {Y α : ℝ} (h : α ∉ Arc T Y) : -α ∉ Arc T Y := by
  rintro ⟨q, q1, qT, b, hb⟩
  apply h
  refine ⟨q, q1, qT, -b, ?_⟩
  rw [show α - ((-b : ℤ) : ℝ) / q = -(-α - b / q) by push_cast; ring, abs_neg]
  exact hb

theorem norm_Gw (lo1 hi1 lo2 hi2 : ℕ) (Y α : ℝ) :
    ‖Gw lo1 hi1 lo2 hi2 Y α‖ = ‖F lo1 hi1 α‖ * ‖F lo2 hi2 (2 * α)‖ * ‖Csum Y α‖ := by
  unfold Gw
  rw [norm_mul, norm_mul, norm_mul, norm_star, norm_e, mul_one]

theorem F_eq_Fsum (lo hi : ℕ) (α : ℝ) :
    F lo hi α = Fsum (P1 lo hi) (fun n => ((Real.log n : ℝ) : ℂ)) α := rfl

/-- The minor arcs. `S₁, S₂` are the squared masses `∑ log² p` of the two prime sums. -/
theorem minor_bound (H : HelfgottWeak) {lo1 hi1 lo2 hi2 N TR TP X : ℕ} {Y Q : ℝ}
    (hY : 1.4e19 ≤ Y) (hR : 4001 ≤ Real.log TR) (hRY : 2 * Real.log TR ≤ Real.log Y)
    (hP : 4001 ≤ Real.log TP) (hPY : 2 * Real.log TP ≤ Real.log Y)
    (hTQ : (TR : ℝ) ≤ Q) (hrad : (TR : ℝ) / Y ≤ Q / N) (hTY : (TR : ℝ) ^ 2 < Y)
    (hX : 1 ≤ X) (hXY : 2 * ((2 * TP : ℕ) : ℝ) ^ 3 * (X : ℝ) ^ 2 < Y)
    (hlo1 : X ≤ lo1) (hlo2 : X ≤ lo2) :
    ‖∫ α in minorArcs N Q, Gw lo1 hi1 lo2 hi2 Y α‖ ≤
      100000 * Y * (TR : ℝ) ^ (-(1 / 5) : ℝ) / 2 *
          (Real.exp 1 * (1 + Real.log TP) ^ 3 / Real.log (X + 1) *
              ∑ p ∈ P1 lo1 hi1, Real.log p ^ 2 +
            Real.exp 1 * (1 + Real.log (2 * TP : ℕ)) ^ 3 / Real.log (X + 1) *
              ∑ p ∈ P1 lo2 hi2, Real.log p ^ 2) +
        100000 * Y * (TP : ℝ) ^ (-(1 / 5) : ℝ) / 2 *
          (∑ p ∈ P1 lo1 hi1, Real.log p ^ 2 + ∑ p ∈ P1 lo2 hi2, Real.log p ^ 2) := by
  have Y0 : 0 < Y := by linarith
  set supR := 100000 * Y * (TR : ℝ) ^ (-(1 / 5) : ℝ)
  set supP := 100000 * Y * (TP : ℝ) ^ (-(1 / 5) : ℝ)
  have TR0 : (0 : ℝ) < TR := by
    by_contra h; push_neg at h
    have : (TR : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hR; linarith
  have TP0 : (0 : ℝ) < TP := by
    by_contra h; push_neg at h
    have : (TP : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hP; linarith
  have sR0 : 0 ≤ supR := by positivity
  have sP0 : 0 ≤ supP := by positivity
  set A := Arc TP Y
  set f1 : ℝ → ℝ := fun α => ‖F lo1 hi1 α‖ ^ 2
  set f2 : ℝ → ℝ := fun α => ‖F lo2 hi2 (2 * α)‖ ^ 2
  have c1 : Continuous f1 := by have := F_continuous lo1 hi1; fun_prop
  have c2 : Continuous f2 := by
    have : Continuous fun α : ℝ => F lo2 hi2 (2 * α) := (F_continuous lo2 hi2).comp (by fun_prop)
    fun_prop
  set g : ℝ → ℝ := fun α => supR / 2 * (A.indicator f1 α + A.indicator f2 α) +
    supP / 2 * (f1 α + f2 α)
  have gi : IntegrableOn g (Set.Icc 0 1) volume := by
    have i1 := (c1.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).indicator (Arc_measurable TP Y)
    have i2 := (c2.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).indicator (Arc_measurable TP Y)
    exact (((i1.add i2).const_mul (supR / 2))).add
      (((c1.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).add
        (c2.integrableOn_Icc (μ := volume) (a := 0) (b := 1))).const_mul (supP / 2))
  have g0 : ∀ α, 0 ≤ g α := by
    intro α
    have := Set.indicator_nonneg (s := A) (fun x _ => by positivity : ∀ x ∈ A, 0 ≤ f1 x) α
    have := Set.indicator_nonneg (s := A) (fun x _ => by positivity : ∀ x ∈ A, 0 ≤ f2 x) α
    have : 0 ≤ f1 α := by positivity
    have : 0 ≤ f2 α := by positivity
    positivity
  -- pointwise bound on the minor arcs
  have pt : ∀ α ∈ minorArcs N Q, ‖Gw lo1 hi1 lo2 hi2 Y α‖ ≤ g α := by
    intro α hα
    rw [norm_Gw]
    have amgm : ‖F lo1 hi1 α‖ * ‖F lo2 hi2 (2 * α)‖ ≤ (f1 α + f2 α) / 2 := by
      simp only [f1, f2]; nlinarith [sq_nonneg (‖F lo1 hi1 α‖ - ‖F lo2 hi2 (2 * α)‖)]
    have p0 : 0 ≤ ‖F lo1 hi1 α‖ * ‖F lo2 hi2 (2 * α)‖ := by positivity
    have offR : α ∉ Arc TR Y := not_arc_of_minor hTQ hrad hTY hα
    have cR : ‖Csum Y α‖ ≤ supR := by
      have := norm_Csum_off_arc H hY hR hRY (neg_not_arc offR)
      rwa [neg_neg] at this
    by_cases hA : α ∈ A
    · have : g α = supR / 2 * (f1 α + f2 α) + supP / 2 * (f1 α + f2 α) := by
        simp only [g, Set.indicator_of_mem hA]
      rw [this]
      have : 0 ≤ f1 α + f2 α := by simp only [f1, f2]; positivity
      calc ‖F lo1 hi1 α‖ * ‖F lo2 hi2 (2 * α)‖ * ‖Csum Y α‖
          ≤ ((f1 α + f2 α) / 2) * supR := mul_le_mul amgm cR (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith
    · have cP : ‖Csum Y α‖ ≤ supP := by
        have := norm_Csum_off_arc H hY hP hPY (neg_not_arc hA)
        rwa [neg_neg] at this
      have : g α = supP / 2 * (f1 α + f2 α) := by
        simp only [g, Set.indicator_of_notMem hA]; ring
      rw [this]
      calc ‖F lo1 hi1 α‖ * ‖F lo2 hi2 (2 * α)‖ * ‖Csum Y α‖
          ≤ ((f1 α + f2 α) / 2) * supP := mul_le_mul amgm cP (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have minor_sub : minorArcs N Q ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset
  have meas := measurableSet_minorArcs N Q
  have Gi : IntegrableOn (fun α => ‖Gw lo1 hi1 lo2 hi2 Y α‖) (minorArcs N Q) volume :=
    ((Gw_continuous lo1 hi1 lo2 hi2 Y).norm.integrableOn_Icc (a := 0) (b := 1)).mono_set minor_sub
  have step1 : ‖∫ α in minorArcs N Q, Gw lo1 hi1 lo2 hi2 Y α‖ ≤ ∫ α in Set.Icc (0 : ℝ) 1, g α := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on Gi (gi.mono_set minor_sub) meas pt).trans ?_
    exact setIntegral_mono_set gi (Filter.Eventually.of_forall g0) (Filter.Eventually.of_forall minor_sub)
  have toII : ∫ α in Set.Icc (0 : ℝ) 1, g α = ∫ α in (0 : ℝ)..1, g α := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [toII] at step1
  have ii1 := ii_indicator (Arc_measurable TP Y) c1 0 1
  have ii2 := ii_indicator (Arc_measurable TP Y) c2 0 1
  have eqI : ∫ α in (0 : ℝ)..1, g α =
      supR / 2 * ((∫ α in (0 : ℝ)..1, A.indicator f1 α) + ∫ α in (0 : ℝ)..1, A.indicator f2 α) +
        supP / 2 * ((∫ α in (0 : ℝ)..1, f1 α) + ∫ α in (0 : ℝ)..1, f2 α) := by
    have ii1 := ii_indicator (Arc_measurable TP Y) c1 0 1
    have ii2 := ii_indicator (Arc_measurable TP Y) c2 0 1
    have ic1 : IntervalIntegrable f1 volume 0 1 := c1.intervalIntegrable 0 1
    have ic2 : IntervalIntegrable f2 volume 0 1 := c2.intervalIntegrable 0 1
    simp only [g]
    rw [intervalIntegral.integral_add ((ii1.add ii2).const_mul _) ((ic1.add ic2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ii1 ii2, intervalIntegral.integral_add ic1 ic2]
  rw [eqI] at step1
  refine step1.trans ?_
  · -- the four integrals
    have J1 : ∫ α in (0 : ℝ)..1, f1 α = ∑ p ∈ P1 lo1 hi1, Real.log p ^ 2 := by
      have := parseval_F lo1 hi1 1 le_rfl
      simp only [Nat.cast_one, one_mul] at this
      exact this
    have J2 : ∫ α in (0 : ℝ)..1, f2 α = ∑ p ∈ P1 lo2 hi2, Real.log p ^ 2 := by
      have := parseval_F lo2 hi2 2 (by norm_num)
      simp only [Nat.cast_ofNat] at this
      exact this
    have hS1 : ∀ n ∈ P1 lo1 hi1, n.Prime ∧ X < n := fun n hn => by
      obtain ⟨⟨a, _⟩, pr, _⟩ := by simpa [P1] using hn
      exact ⟨pr, by omega⟩
    have hS2 : ∀ n ∈ P1 lo2 hi2, n.Prime ∧ X < n := fun n hn => by
      obtain ⟨⟨a, _⟩, pr, _⟩ := by simpa [P1] using hn
      exact ⟨pr, by omega⟩
    have TP3 : 3 ≤ TP := by
      by_contra h; push_neg at h
      have : (TP : ℝ) ≤ 2 := by exact_mod_cast (by omega : TP ≤ 2)
      have : Real.log TP ≤ Real.log 2 := Real.log_le_log TP0 this
      have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    have hXY1 : 2 * (TP : ℝ) ^ 3 * (X : ℝ) ^ 2 < Y := by
      have : (TP : ℝ) ^ 3 ≤ ((2 * TP : ℕ) : ℝ) ^ 3 := by
        gcongr; push_cast; linarith
      nlinarith [sq_nonneg (X : ℝ)]
    have I1 : ∫ α in (0 : ℝ)..1, A.indicator f1 α ≤
        Real.exp 1 * (1 + Real.log TP) ^ 3 / Real.log (X + 1) * ∑ p ∈ P1 lo1 hi1, Real.log p ^ 2 :=
      sharper (P1 lo1 hi1) (fun n => Real.log n) TP3 hX hXY1 hS1
    have I2 : ∫ α in (0 : ℝ)..1, A.indicator f2 α ≤
        Real.exp 1 * (1 + Real.log (2 * TP : ℕ)) ^ 3 / Real.log (X + 1) *
          ∑ p ∈ P1 lo2 hi2, Real.log p ^ 2 := by
      set h2 : ℝ → ℝ := (Arc (2 * TP) Y).indicator (fun γ => ‖F lo2 hi2 γ‖ ^ 2)
      have cF : Continuous fun γ : ℝ => ‖F lo2 hi2 γ‖ ^ 2 := by
        have := F_continuous lo2 hi2; fun_prop
      have hper : Function.Periodic h2 1 := by
        intro γ
        simp only [h2]
        by_cases hγ : γ ∈ Arc (2 * TP) Y
        · have : γ + 1 ∈ Arc (2 * TP) Y := by
            have := (Arc_add_int (2 * TP) Y γ 1).mpr hγ; simpa using this
          rw [Set.indicator_of_mem this, Set.indicator_of_mem hγ, F_add_one]
        · have : γ + 1 ∉ Arc (2 * TP) Y := by
            intro h; apply hγ; exact (Arc_add_int (2 * TP) Y γ 1).mp (by simpa using h)
          rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hγ]
      have hii : ∀ a b : ℝ, IntervalIntegrable h2 volume a b :=
        fun a b => ii_indicator (Arc_measurable _ _) cF a b
      have mono : ∫ α in (0 : ℝ)..1, A.indicator f2 α ≤ ∫ α in (0 : ℝ)..1, h2 (2 * α) := by
        have hc2 : IntervalIntegrable (fun α => h2 (2 * α)) volume 0 1 := by
          have meas' : MeasurableSet ((fun α : ℝ => 2 * α) ⁻¹' Arc (2 * TP) Y) :=
            (Arc_measurable _ _).preimage (measurable_const_mul 2)
          have e : (fun α => h2 (2 * α)) =
              ((fun α : ℝ => 2 * α) ⁻¹' Arc (2 * TP) Y).indicator f2 := by
            funext α; simp only [h2, f2, Set.indicator, Set.mem_preimage]; rfl
          rw [e]; exact ii_indicator meas' c2 0 1
        refine intervalIntegral.integral_mono_on (by norm_num) ii2 hc2 fun α _ => ?_
        by_cases hα : α ∈ A
        · rw [Set.indicator_of_mem hα]
          simp only [h2, Set.indicator_of_mem (two_mul_mem_arc Y0 hα), f2]
          exact le_rfl
        · rw [Set.indicator_of_notMem hα]
          simp only [h2]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
      rw [integral_comp_two hper hii] at mono
      refine mono.trans ?_
      exact sharper (P1 lo2 hi2) (fun n => Real.log n) (by omega) hX hXY hS2
    rw [J1, J2]
    have := mul_le_mul_of_nonneg_left (add_le_add I1 I2) (by positivity : (0 : ℝ) ≤ supR / 2)
    linarith

end

end Young.Explicit3
