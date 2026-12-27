/- Source: claude-lean-analytic, LinMain.lean. -/
/-
The lower bound for the LinearForms circle integral and `Young.LinearForms`.
-/
import WithBV.Circle.LinFinal

open Real Complex Finset MeasureTheory intervalIntegral Filter
open RHDirect.Vinogradov

namespace Young.Linear

noncomputable section

local notation "μ" => ArithmeticFunction.moebius

theorem integral_split (lo1 hi1 lo2 hi2 M N : ℕ) (Q : ℝ) :
    (∫ α in (0 : ℝ)..1, G lo1 hi1 lo2 hi2 M α) =
      (∫ α in majorArcs N Q, G lo1 hi1 lo2 hi2 M α) +
      (∫ α in minorArcs N Q, G lo1 hi1 lo2 hi2 M α) := by
  have hIcc : IntegrableOn (G lo1 hi1 lo2 hi2 M) (Set.Icc (0 : ℝ) 1) :=
    (continuous_G _ _ _ _ _).integrableOn_Icc
  have hsub_maj : majorArcs N Q ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left
  have hsub_min : minorArcs N Q ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset
  have hunion : majorArcs N Q ∪ minorArcs N Q = Set.Icc (0 : ℝ) 1 :=
    Set.union_sdiff_cancel hsub_maj
  have hdisj : Disjoint (majorArcs N Q) (minorArcs N Q) := disjoint_sdiff_self_right
  calc (∫ α in (0 : ℝ)..1, G lo1 hi1 lo2 hi2 M α)
      = ∫ α in Set.Icc (0 : ℝ) 1, G lo1 hi1 lo2 hi2 M α := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    _ = ∫ α in majorArcs N Q ∪ minorArcs N Q, G lo1 hi1 lo2 hi2 M α := by rw [hunion]
    _ = _ := MeasureTheory.setIntegral_union hdisj (measurableSet_minorArcs N Q)
          (hIcc.mono_set hsub_maj) (hIcc.mono_set hsub_min)

/-- The truncated singular series is real and at least `1/2`. -/
theorem sum_A (K : ℕ) (hK : 2 ≤ K) :
    ∃ s : ℝ, (∑ q ∈ Icc 1 K, A q) = s ∧ 1 / 2 ≤ s := by
  have hr : ∀ q ∈ Icc 1 K, A q = ((A q).re : ℂ) ∧ 0 ≤ (A q).re := by
    intro q hq
    obtain ⟨r, hA, h0, _⟩ := A_real q (mem_Icc.mp hq).1
    rw [hA]; simp [h0]
  refine ⟨∑ q ∈ Icc 1 K, (A q).re, ?_, ?_⟩
  · rw [Complex.ofReal_sum]; exact sum_congr rfl fun q hq => (hr q hq).1
  · have sub : ({1, 2} : Finset ℕ) ⊆ Icc 1 K := by
      intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp <;> omega
    have := sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => (hr q hq).2)
    rw [sum_pair (by norm_num), A_one, A_two] at this
    norm_num at this ⊢
    linarith

theorem sum_log_sq_P1 (lo hi : ℕ) (X : ℕ) (h : hi ≤ X) :
    ∑ p ∈ P1 lo hi, Real.log p ^ 2 ≤ X * Real.log X ^ 2 := by
  calc _ ≤ ∑ _p ∈ P1 lo hi, Real.log X ^ 2 := sum_le_sum fun p hp => by
        simp only [P1, mem_filter, mem_Ioc] at hp
        have a := Real.log_natCast_nonneg p
        have b : Real.log p ≤ Real.log X :=
          Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast (show p ≤ X by omega))
        nlinarith
    _ = (P1 lo hi).card * Real.log X ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ X * Real.log X ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (P1 lo hi).card ≤ X := by
          refine (card_filter_le _ _).trans ?_; rw [Nat.card_Ioc]; omega
        exact_mod_cast this

theorem two_rpow_lt_self (B : ℝ) : ∀ᶠ x : ℝ in atTop, 2 * Real.log x ^ (3 * B) < x := by
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ (3 * B) / x) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 * B) zero_lt_one).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [Real.rpow_one]
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (0 : ℝ)] with x hlt hpos
  have := (div_lt_iff₀ hpos).mp hlt
  linarith

/-- The circle integral is at least `Y²` for large `Y`. -/
theorem main_lower : ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
    (Y : ℝ) ^ 2 ≤
      (∫ α in (0 : ℝ)..1, G (2 * Y - 2) (4 * Y - 1) (4 * Y - 2) (6 * Y - 1) (16 * Y) α).re := by
  obtain ⟨B, C, hB, hC, hmin⟩ := vinogradov_minor_arc_sup_bound 3 (by norm_num)
  set D : ℝ := 3 * B + 4 with hD
  obtain ⟨Y1, harcs⟩ := arcs_ok B D hB (by positivity)
  have tB : Tendsto (fun x : ℝ => Real.log x ^ B) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop
  have t2 : Tendsto (fun x : ℝ => Real.log x ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop
  have ev : ∀ᶠ x : ℝ in atTop,
      2 * Real.log x ^ (3 * B) < x ∧ 160 ≤ Real.log x ^ B ∧
      393216 * 2 ^ D ≤ Real.log x ^ 2 ∧ 1024 * C ≤ Real.log x ∧ 2 ≤ Real.log x :=
    (two_rpow_lt_self B).and ((tB.eventually_ge_atTop _).and ((t2.eventually_ge_atTop _).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and (Real.tendsto_log_atTop.eventually_ge_atTop _))))
  obtain ⟨X, hX⟩ := eventually_atTop.mp ev
  refine ⟨Y1 + ⌈X⌉₊ + 2, fun Y hY => ?_⟩
  have Y2 : 2 ≤ Y := by omega
  have hN : X ≤ ((16 * Y : ℕ) : ℝ) := by
    have : (⌈X⌉₊ : ℝ) ≤ ((16 * Y : ℕ) : ℝ) := by exact_mod_cast (show ⌈X⌉₊ ≤ 16 * Y by omega)
    exact (Nat.le_ceil X).trans this
  obtain ⟨c1, c2, c3, c4, c5⟩ := hX _ hN
  have arcs := harcs Y (by omega)
  set N : ℕ := 16 * Y with hNdef
  set L := Real.log (N : ℝ) with hL
  set Q := L ^ B with hQdef
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have L0 : 0 < L := by linarith
  have Q1 : 1 ≤ Q := by linarith
  have Q3 : Q ^ 3 = L ^ (3 * B) := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul L0.le]; congr 1; push_cast; ring
  have hQN : 2 * Q ^ 3 < (N : ℝ) := by rw [Q3]; exact c1
  have QQ3 : Q ≤ Q ^ 3 := le_self_pow₀ Q1 (by norm_num)
  have δpos : 0 < Q / N := by positivity
  have δhalf : Q / N ≤ 1 / 2 := by rw [div_le_iff₀ Npos]; linarith
  have K2 : 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by norm_num; linarith)
  -- bounds used on the arcs
  set W : ℝ := ((N + 1 : ℕ) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) with hW
  have LN1 : L ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_le_log Npos (by push_cast; linarith)
  have W1 : ((N + 1 : ℕ) : ℝ) ≤ W := le_mul_of_one_le_right (by positivity) (by linarith)
  have xlogx : ∀ h : ℕ, h ≤ N + 1 → (h : ℝ) * Real.log h ≤ W := by
    intro h hh
    rcases Nat.eq_zero_or_pos h with rfl | hp
    · simp only [Nat.cast_zero, zero_mul]; positivity
    exact mul_le_mul (by exact_mod_cast hh)
      (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hh))
      (Real.log_natCast_nonneg h) (by positivity)
  have η0 : 0 ≤ 4 * 2 ^ D * (N : ℝ) / L ^ D := by positivity
  have approx : ∀ q ∈ Icc 1 ⌊Q⌋₊, ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∀ β : ℝ, |β| ≤ Q / N →
        ‖F (2 * Y - 2) (4 * Y - 1) ((a : ℝ) / q + β) - kappa a q * V (2 * Y - 2) (4 * Y - 1) β‖ ≤
          4 * 2 ^ D * (N : ℝ) / L ^ D ∧
        ‖F (4 * Y - 2) (6 * Y - 1) (2 * ((a : ℝ) / q + β)) -
            kappa2 a q * V (4 * Y - 2) (6 * Y - 1) (2 * β)‖ ≤ 4 * 2 ^ D * (N : ℝ) / L ^ D ∧
        ‖S N ((a : ℝ) / q + β) - (μ q : ℂ) / (q.totient : ℂ) * v N β‖ ≤
          4 * 2 ^ D * (N : ℝ) / L ^ D ∧
        ‖F (4 * Y - 2) (6 * Y - 1) (2 * ((a : ℝ) / q + β))‖ ≤ W ∧ ‖S N ((a : ℝ) / q + β)‖ ≤ W ∧
        ‖kappa a q * V (2 * Y - 2) (4 * Y - 1) β‖ ≤ W ∧
        ‖kappa2 a q * V (4 * Y - 2) (6 * Y - 1) (2 * β)‖ ≤ W := by
    intro q hq a ha β hβ
    obtain ⟨a1, a2, a3⟩ := arcs q hq a ha β hβ
    refine ⟨a1, a2, a3, ?_, ?_, ?_, ?_⟩
    · exact (norm_F_le' _ _ _).trans (xlogx _ (by omega))
    · exact (norm_S_le' _ _).trans le_rfl
    · rw [norm_mul]
      refine (mul_le_mul (norm_kappa_le a q) (norm_V_le_card _ _ β) (norm_nonneg _) (by norm_num)).trans ?_
      have : ((4 * Y - 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 * Y - 1 ≤ N + 1 by omega)
      linarith
    · rw [norm_mul]
      refine (mul_le_mul (norm_kappa_le _ _) (norm_V_le_card _ _ _) (norm_nonneg _) (by norm_num)).trans ?_
      have : ((6 * Y - 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 * Y - 1 ≤ N + 1 by omega)
      linarith
  have hmaj := major_approx (lo1 := 2 * Y - 2) (hi1 := 4 * Y - 1) (lo2 := 4 * Y - 2)
    (hi2 := 6 * Y - 1) (M := N) (N := N) Q1 hQN η0 approx
  obtain ⟨s, hs, hs2⟩ := sum_A ⌊Q⌋₊ K2
  rw [hs] at hmaj
  -- the singular integral
  have hcnt := J_full (lo1 := 2 * Y - 2) (hi1 := 4 * Y - 1) (lo2 := 4 * Y - 2) (hi2 := 6 * Y - 1)
    (M := N) (by omega)
  have htail := J_tail (lo1 := 2 * Y - 2) (hi1 := 4 * Y - 1) (lo2 := 4 * Y - 2) (hi2 := 6 * Y - 1)
    (M := N) (by omega) (by omega) δpos δhalf
  rw [hcnt] at htail
  set Jδ := ∫ β in (-(Q / N))..(Q / N), J (2 * Y - 2) (4 * Y - 1) (4 * Y - 2) (6 * Y - 1) N β
  have cnt : (((4 * Y - 1 - (2 * Y - 2)) * (6 * Y - 1 - (4 * Y - 2)) : ℕ) : ℝ) = (2 * Y + 1) ^ 2 := by
    rw [show (4 * Y - 1 - (2 * Y - 2)) * (6 * Y - 1 - (4 * Y - 2)) = (2 * Y + 1) * (2 * Y + 1) by
      have : 4 * Y - 1 - (2 * Y - 2) = 2 * Y + 1 := by omega
      have : 6 * Y - 1 - (4 * Y - 2) = 2 * Y + 1 := by omega
      simp [*]]
    push_cast; ring
  set T := (((6 * Y - 1 - (4 * Y - 2) : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ)) / (2 * (Q / N)) with hT
  have T_le : T ≤ (Y : ℝ) ^ 2 := by
    rw [hT, div_le_iff₀ (by positivity)]
    have e1 : ((6 * Y - 1 - (4 * Y - 2) : ℕ) : ℝ) = 2 * Y + 1 := by
      rw [show 6 * Y - 1 - (4 * Y - 2) = 2 * Y + 1 by omega]; push_cast; ring
    rw [e1, hNdef]; push_cast
    have : (2 * (Y : ℝ) + 1 + (16 * Y + 1)) ≤ 20 * Y := by
      have : (2:ℝ) ≤ Y := by exact_mod_cast Y2
      linarith
    rw [show (Y : ℝ) ^ 2 * (2 * (Q / (16 * Y))) = Y * Q / 8 by field_simp; ring]
    have Yp : (0:ℝ) < Y := by positivity
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have reJ : (2 * (Y : ℝ) + 1) ^ 2 - T ≤ Jδ.re := by
    have := Complex.abs_re_le_norm (Jδ - (((((4 * Y - 1 - (2 * Y - 2)) * (6 * Y - 1 - (4 * Y - 2)) : ℕ) : ℂ))))
    rw [Complex.sub_re, Complex.natCast_re, cnt] at this
    have := (abs_le.mp (this.trans htail)).1
    linarith
  clear_value T
  -- the minor arcs
  have hS := hmin N (by omega)
  set Ssup := C * (N : ℝ) / L ^ (3 : ℝ) with hSsup
  have hmin' := minor_bound (2 * Y - 2) (4 * Y - 1) (4 * Y - 2) (6 * Y - 1) N N Q Ssup
    (by positivity) (fun α hα => hS α hα)
  have s1 := sum_log_sq_P1 (2 * Y - 2) (4 * Y - 1) N (by omega)
  have s2 := sum_log_sq_P1 (4 * Y - 2) (6 * Y - 1) N (by omega)
  have minor_le : Ssup * ((∑ p ∈ P1 (2 * Y - 2) (4 * Y - 1), Real.log p ^ 2 +
      ∑ p ∈ P1 (4 * Y - 2) (6 * Y - 1), Real.log p ^ 2) / 2) ≤ (Y : ℝ) ^ 2 / 4 := by
    have hsum : (∑ p ∈ P1 (2 * Y - 2) (4 * Y - 1), Real.log p ^ 2 +
        ∑ p ∈ P1 (4 * Y - 2) (6 * Y - 1), Real.log p ^ 2) / 2 ≤ (N : ℝ) * L ^ 2 := by linarith
    have L3 : L ^ (3 : ℝ) = L ^ 3 := by rw [← Real.rpow_natCast]; norm_num
    calc _ ≤ Ssup * ((N : ℝ) * L ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C * (N : ℝ) ^ 2 / L := by rw [hSsup, L3]; field_simp
      _ ≤ _ := by
          rw [div_le_div_iff₀ L0 (by norm_num), hNdef]; push_cast
          have h := mul_le_mul_of_nonneg_left c4 (sq_nonneg (Y : ℝ))
          nlinarith [h]
  -- the major arc error
  have W4 : W ≤ 4 * N * L := by
    have a : ((N + 1 : ℕ) : ℝ) ≤ 2 * N := by push_cast; linarith [show (1:ℝ) ≤ N by linarith]
    have b : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * L := by
      have := Real.log_le_log (by positivity) a
      rw [Real.log_mul (by norm_num) Npos.ne'] at this
      have : Real.log 2 ≤ L := by
        have := Real.log_two_lt_d9; linarith
      linarith
    calc W ≤ (2 * N) * (2 * L) := mul_le_mul a b (Real.log_natCast_nonneg _) (by positivity)
      _ = _ := by ring
  have W0 : 0 ≤ W := by positivity
  clear_value W
  have major_le : Q ^ 2 * (2 * (Q / N) * (3 * (4 * 2 ^ D * (N : ℝ) / L ^ D) * W ^ 2)) ≤
      (Y : ℝ) ^ 2 / 4 := by
    have LD : L ^ D = L ^ (3 * B) * L ^ 4 := by
      rw [hD, Real.rpow_add L0, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    have Lp4 : 0 < L ^ 4 := by positivity
    have e : Q ^ 2 * (2 * (Q / N) * (3 * (4 * 2 ^ D * (N : ℝ) / L ^ D) * W ^ 2)) =
        24 * 2 ^ D * W ^ 2 / L ^ 4 := by
      rw [LD, ← Q3]
      have : Q ^ 3 ≠ 0 := by positivity
      field_simp
      ring
    have W2 : W ^ 2 ≤ 16 * (N : ℝ) ^ 2 * L ^ 2 :=
      calc W ^ 2 ≤ (4 * N * L) ^ 2 := pow_le_pow_left₀ W0 W4 2
        _ = 16 * (N : ℝ) ^ 2 * L ^ 2 := by ring
    have e2 : 24 * 2 ^ D * W ^ 2 / L ^ 4 ≤ 24 * 2 ^ D * (16 * (N : ℝ) ^ 2 * L ^ 2) / L ^ 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left W2 (by positivity)) Lp4.le
    have e3 : 24 * 2 ^ D * (16 * (N : ℝ) ^ 2 * L ^ 2) / L ^ 4 = 384 * 2 ^ D * (N : ℝ) ^ 2 / L ^ 2 := by
      field_simp; ring
    have e4 : 384 * 2 ^ D * (N : ℝ) ^ 2 / L ^ 2 ≤ (Y : ℝ) ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN2 : (N : ℝ) ^ 2 = 256 * (Y : ℝ) ^ 2 := by
        have : (N : ℝ) = 16 * Y := by rw [hNdef]; push_cast; ring
        rw [this]; ring
      have h := mul_le_mul_of_nonneg_right c3 (sq_nonneg (Y : ℝ))
      calc 384 * 2 ^ D * (N : ℝ) ^ 2 * 4 = 1536 * 2 ^ D * (N : ℝ) ^ 2 := by ring
        _ = 393216 * 2 ^ D * (Y : ℝ) ^ 2 := by rw [hN2]; ring
        _ ≤ L ^ 2 * (Y : ℝ) ^ 2 := h
        _ = (Y : ℝ) ^ 2 * L ^ 2 := by ring
    rw [e]
    linarith
  -- assemble
  rw [integral_split _ _ _ _ N N Q, Complex.add_re]
  have r1 : (s * Jδ).re = s * Jδ.re := by rw [Complex.re_ofReal_mul]
  have r2 := Complex.abs_re_le_norm ((∫ α in majorArcs N Q,
      G (2 * Y - 2) (4 * Y - 1) (4 * Y - 2) (6 * Y - 1) N α) - s * Jδ)
  rw [Complex.sub_re, r1] at r2
  have r3 := Complex.abs_re_le_norm (∫ α in minorArcs N Q,
      G (2 * Y - 2) (4 * Y - 1) (4 * Y - 2) (6 * Y - 1) N α)
  have hmaj' := (abs_le.mp (r2.trans (hmaj.trans major_le))).1
  have hmin'' := (abs_le.mp (r3.trans (hmin'.trans minor_le))).1
  have main : (3 / 2 : ℝ) * Y ^ 2 ≤ s * Jδ.re := by
    have sq : (2 * (Y : ℝ) + 1) ^ 2 = 4 * (Y : ℝ) ^ 2 + 4 * Y + 1 := by ring
    have Y0 : (0:ℝ) ≤ Y := by positivity
    have Y20 : (0:ℝ) ≤ (Y : ℝ) ^ 2 := by positivity
    have a : 3 * (Y : ℝ) ^ 2 ≤ (2 * Y + 1) ^ 2 - T := by rw [sq]; linarith
    have b : 0 ≤ (2 * (Y : ℝ) + 1) ^ 2 - T := by linarith
    calc (3 / 2 : ℝ) * Y ^ 2 ≤ (1 / 2) * ((2 * Y + 1) ^ 2 - T) := by linarith
      _ ≤ s * ((2 * Y + 1) ^ 2 - T) := mul_le_mul_of_nonneg_right hs2 b
      _ ≤ s * Jδ.re := mul_le_mul_of_nonneg_left reJ (by linarith)
  linarith

/-- Young's LinearForms: at least `4^s / (8 s³)` pairs in `small (2^s)` for large `s`. -/
theorem linearForms : Young.LinearForms := by
  obtain ⟨Y0, h⟩ := main_lower
  refine ⟨1 / 8, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (Y0 + 4)] with s hs
  unfold Young.SmallPrimeBound
  set Y : ℕ := 2 ^ s with hY
  have sY : s < Y := Nat.lt_two_pow_self
  have Y1 : 1 ≤ Y := Nat.one_le_two_pow
  have low := h Y (by omega)
  have up := re_integral_G_le (lo1 := 2 * Y - 2) (hi1 := 4 * Y - 1) (lo2 := 4 * Y - 2)
    (hi2 := 6 * Y - 1) (M := 16 * Y) (by omega) (by omega) (by omega)
  have cnt := pairs_le_small Y1 (16 * Y)
  have s4 : (4 : ℝ) ≤ s := by exact_mod_cast (show 4 ≤ s by omega)
  have logM : Real.log ((16 * Y : ℕ) : ℝ) ≤ 2 * s := by
    have e : ((16 * Y : ℕ) : ℝ) = 2 ^ (s + 4) := by rw [hY]; push_cast; ring
    rw [e, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    nlinarith
  have logM0 : 0 ≤ Real.log ((16 * Y : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have c0 : (0 : ℝ) ≤ ((pairs (2 * Y - 2) (4 * Y - 1) (4 * Y - 2) (6 * Y - 1) (16 * Y)).card : ℝ) := by
    positivity
  have cube : Real.log ((16 * Y : ℕ) : ℝ) ^ 3 ≤ 8 * (s : ℝ) ^ 3 := by
    calc Real.log ((16 * Y : ℕ) : ℝ) ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ logM0 logM 3
      _ = 8 * (s : ℝ) ^ 3 := by ring
  have key : (Y : ℝ) ^ 2 ≤ 8 * (s : ℝ) ^ 3 * ((Young.small Y).card : ℝ) := by
    calc (Y : ℝ) ^ 2 ≤ _ := low.trans up
      _ ≤ 8 * (s : ℝ) ^ 3 * ((pairs (2 * Y - 2) (4 * Y - 1) (4 * Y - 2) (6 * Y - 1) (16 * Y)).card : ℝ) :=
          mul_le_mul_of_nonneg_right cube c0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast cnt) (by positivity)
  have Y2 : (Y : ℝ) ^ 2 = (2 : ℝ) ^ (2 * s) := by rw [hY]; push_cast; ring
  rw [Y2] at key
  have spos : (0 : ℝ) < (s : ℝ) ^ 3 := by positivity
  rw [div_le_iff₀ spos]
  linarith

end

end Young.Linear
