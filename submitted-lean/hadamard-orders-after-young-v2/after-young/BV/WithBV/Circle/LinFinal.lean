/- Source: claude-lean-analytic, LinFinal.lean. -/
/-
LinearForms: at least `a · 4^s / s^3` pairs in `Young.small (2^s)`, by the circle method.
-/
import WithBV.Circle.LinArcs
import Young.Normalized

open Real Complex Finset MeasureTheory intervalIntegral Filter
open RHDirect.Vinogradov

namespace Young.Linear

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e
local notation "μ" => ArithmeticFunction.moebius

theorem norm_mu_div_le (q : ℕ) : ‖(μ q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have t : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have m : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  rw [div_le_one (by linarith)]; linarith

theorem norm_kappa_le (a q : ℕ) : ‖kappa a q‖ ≤ 1 := by
  unfold kappa
  rw [norm_mul]
  have : ‖∑ j ∈ range 4, ee (-((j : ℝ) / 4)) *
      ((μ (qj a q j) : ℂ) / ((qj a q j).totient : ℂ))‖ ≤ 4 := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ range 4, (1 : ℝ) := sum_le_sum fun j _ => by
          rw [norm_mul, norm_e, one_mul]; exact norm_mu_div_le _
      _ = 4 := by simp
  have n4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [n4]; linarith

theorem norm_V_le_card (lo hi : ℕ) (β : ℝ) : ‖V lo hi β‖ ≤ (hi : ℝ) := by
  unfold V
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_e, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
  exact_mod_cast Nat.sub_le hi lo

theorem sum_log_le (T : Finset ℕ) (X : ℕ) (h : ∀ p ∈ T, 1 ≤ p ∧ p ≤ X) (hc : T.card ≤ X) :
    ∑ p ∈ T, Real.log p ≤ X * Real.log X := by
  calc _ ≤ ∑ _p ∈ T, Real.log X := sum_le_sum fun p hp => by
        obtain ⟨a, b⟩ := h p hp
        exact Real.log_le_log (by exact_mod_cast a) (by exact_mod_cast b)
    _ = T.card * Real.log X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ X * Real.log X := by
        rcases Nat.eq_zero_or_pos X with rfl | hX
        · simp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
          (Real.log_nonneg (by exact_mod_cast hX))

theorem norm_F_le' (lo hi : ℕ) (α : ℝ) : ‖F lo hi α‖ ≤ hi * Real.log hi := by
  refine (norm_F_le lo hi α).trans (sum_log_le _ _ (fun p hp => ?_) ?_)
  · simp only [P1, mem_filter, mem_Ioc] at hp; omega
  · refine (card_filter_le _ _).trans ?_; rw [Nat.card_Ioc]; omega

theorem norm_S_le' (N : ℕ) (α : ℝ) : ‖S N α‖ ≤ (N + 1 : ℕ) * Real.log (N + 1 : ℕ) := by
  refine (norm_S_le N α).trans (sum_log_le _ _ (fun p hp => ?_) ?_)
  · simp only [mem_filter, mem_range] at hp; exact ⟨hp.2.one_lt.le, by omega⟩
  · exact (card_filter_le _ _).trans (by rw [card_range])

/-- The three major arc approximations hold on every arc for large `Y`. -/
theorem arcs_ok (B D : ℝ) (hB : 1 ≤ B) (hD : 0 ≤ D) : ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
    ∀ q ∈ Icc 1 ⌊Real.log ((16 * Y : ℕ) : ℝ) ^ B⌋₊, ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∀ β : ℝ, |β| ≤ Real.log ((16 * Y : ℕ) : ℝ) ^ B / ((16 * Y : ℕ) : ℝ) →
        ‖F (2 * Y - 2) (4 * Y - 1) ((a : ℝ) / q + β) - kappa a q * V (2 * Y - 2) (4 * Y - 1) β‖ ≤
          4 * 2 ^ D * ((16 * Y : ℕ) : ℝ) / Real.log ((16 * Y : ℕ) : ℝ) ^ D ∧
        ‖F (4 * Y - 2) (6 * Y - 1) (2 * ((a : ℝ) / q + β)) -
            kappa2 a q * V (4 * Y - 2) (6 * Y - 1) (2 * β)‖ ≤
          4 * 2 ^ D * ((16 * Y : ℕ) : ℝ) / Real.log ((16 * Y : ℕ) : ℝ) ^ D ∧
        ‖S (16 * Y) ((a : ℝ) / q + β) - (μ q : ℂ) / (q.totient : ℂ) * v (16 * Y) β‖ ≤
          4 * 2 ^ D * ((16 * Y : ℕ) : ℝ) / Real.log ((16 * Y : ℕ) : ℝ) ^ D := by
  obtain ⟨N1, _, h1⟩ := single_arc_S_approx (B + 1) D (by linarith) hD
  obtain ⟨N2, _, h2⟩ := single_arc_S_approx B D hB hD
  have ev : ∀ᶠ x : ℝ in atTop, (2:ℝ) ^ (B + 4) ≤ Real.log x ∧ 2 * Real.log 16 ≤ Real.log x :=
    (Real.tendsto_log_atTop.eventually_ge_atTop _).and (Real.tendsto_log_atTop.eventually_ge_atTop _)
  obtain ⟨X, hX⟩ := eventually_atTop.mp ev
  refine ⟨N1 + N2 + ⌈X⌉₊ + 2, fun Y hY => ?_⟩
  intro q hq a ha β hβ
  set N : ℕ := 16 * Y with hNdef
  have Y2 : 2 ≤ Y := by omega
  have NX : X ≤ (N : ℝ) := by
    have : (⌈X⌉₊ : ℝ) ≤ N := by exact_mod_cast (show ⌈X⌉₊ ≤ N by omega)
    exact (Nat.le_ceil X).trans this
  obtain ⟨e1, e2⟩ := hX N NX
  set LN := Real.log (N : ℝ) with hLN
  have L16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have LNpos : 0 < LN := by linarith
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set Q := LN ^ B with hQ
  have Q0 : 0 < Q := Real.rpow_pos_of_pos LNpos B
  have hq1 := (mem_Icc.mp hq).1
  have hqQ : (q : ℝ) ≤ Q := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le Q0.le)
  have q0 : q ≠ 0 := by omega
  -- the lengths
  have lenfacts : ∀ L : ℕ, Y ≤ L → L ≤ N →
      N1 ≤ L ∧ LN / 2 ≤ Real.log L ∧ 8 * Q ≤ Real.log L ^ (B + 1) ∧
        (L : ℝ) / Real.log L ^ D ≤ 2 ^ D * (N : ℝ) / LN ^ D := by
    intro L hYL hLN'
    have Lpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hL16 : (N : ℝ) / 16 ≤ L := by
      rw [hNdef]; push_cast; have : (Y : ℝ) ≤ L := by exact_mod_cast hYL
      linarith
    have lL : LN / 2 ≤ Real.log L := by
      have := Real.log_le_log (by positivity) hL16
      rw [Real.log_div (by positivity) (by norm_num)] at this
      linarith
    refine ⟨by omega, lL, ?_, ?_⟩
    · have h2 : (LN / 2) ^ (B + 1) ≤ Real.log L ^ (B + 1) :=
        Real.rpow_le_rpow (by positivity) lL (by linarith)
      have h3 : (LN / 2) ^ (B + 1) = Q * LN / 2 ^ (B + 1) := by
        rw [Real.div_rpow LNpos.le (by norm_num), Real.rpow_add_one LNpos.ne', hQ]
      have h4 : (2:ℝ) ^ (B + 4) = 2 ^ (B + 1) * 8 := by
        rw [show B + 4 = (B + 1) + 3 by ring, Real.rpow_add (by norm_num)]; norm_num
      have h5 : 0 < (2:ℝ) ^ (B + 1) := by positivity
      have : 8 * Q ≤ Q * LN / 2 ^ (B + 1) := by
        rw [le_div_iff₀ h5]; nlinarith
      linarith
    · have lLpos : 0 < Real.log L := by linarith
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos lLpos D) (Real.rpow_pos_of_pos LNpos D)]
      have a1 : LN ^ D ≤ 2 ^ D * Real.log L ^ D := by
        rw [← Real.mul_rpow (by norm_num) lLpos.le]
        exact Real.rpow_le_rpow LNpos.le (by linarith) hD
      have a2 : (L : ℝ) ≤ N := by exact_mod_cast hLN'
      calc (L : ℝ) * LN ^ D ≤ N * (2 ^ D * Real.log L ^ D) :=
            mul_le_mul a2 a1 (by positivity) (by positivity)
        _ = _ := by ring
  have ε0 : 0 ≤ 2 ^ D * (N : ℝ) / LN ^ D := by positivity
  -- approximation of `S L` at a shifted fraction
  have Sapprox : ∀ L : ℕ, Y ≤ L → L ≤ N → ∀ r b : ℕ, 1 ≤ r → (r : ℝ) ≤ 8 * Q → Nat.Coprime b r →
      ∀ γ : ℝ, |γ| ≤ 2 * Q / N →
        ‖S L ((b : ℝ) / r + γ) - (μ r : ℂ) / (r.totient : ℂ) * v L γ‖ ≤ 2 ^ D * (N : ℝ) / LN ^ D := by
    intro L hYL hLN' r b r1 rQ cop γ hγ
    obtain ⟨n1, lL, q8, lε⟩ := lenfacts L hYL hLN'
    have Lpos : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    refine le_trans ?_ lε
    refine h1 L n1 r (mem_Icc.mpr ⟨r1, Nat.le_floor (rQ.trans q8)⟩) b cop γ ?_
    calc |γ| ≤ 2 * Q / N := hγ
      _ ≤ 8 * Q / L := by
          rw [div_le_div_iff₀ Npos Lpos]
          have : (L : ℝ) ≤ N := by exact_mod_cast hLN'
          nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right q8 Lpos.le
  have hβ2 : |β| ≤ 2 * Q / N := hβ.trans (div_le_div_of_nonneg_right (by linarith) Npos.le)
  have h2β : |2 * β| ≤ 2 * Q / N := by
    rw [abs_mul, abs_two, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hβ (by norm_num)
  have four : 4 * 2 ^ D * (N : ℝ) / LN ^ D = 4 * (2 ^ D * (N : ℝ) / LN ^ D) := by ring
  rw [four]
  refine ⟨?_, ?_, ?_⟩
  · have := F_major (lo := 2 * Y - 2) (hi := 4 * Y - 1) (by omega) q0 β (2 ^ D * (N : ℝ) / LN ^ D)
      (fun jj _ L hL => by
        have hL' : L = 2 * Y - 2 ∨ L = 4 * Y - 1 := by simpa using hL
        have hb : (qj a q jj : ℝ) ≤ 8 * Q := by
          have : (qj a q jj : ℝ) ≤ 4 * q := by exact_mod_cast qj_le jj
          linarith
        exact Sapprox L (by omega) (by omega) _ _ (Nat.one_le_iff_ne_zero.mpr (qj_ne_zero q0 jj))
          hb (aj_coprime q0 jj) β hβ2)
    rw [v_sub_v (by omega)] at this
    linarith
  · have q20 := q2_ne_zero (a := a) q0
    have := F_major (lo := 4 * Y - 2) (hi := 6 * Y - 1) (by omega) q20 (2 * β)
      (2 ^ D * (N : ℝ) / LN ^ D)
      (fun jj _ L hL => by
        have hL' : L = 4 * Y - 2 ∨ L = 6 * Y - 1 := by simpa using hL
        have hb : (qj (a2 a q) (q2 a q) jj : ℝ) ≤ 8 * Q := by
          have : (qj (a2 a q) (q2 a q) jj : ℝ) ≤ 4 * q :=
            by exact_mod_cast (qj_le jj).trans (Nat.mul_le_mul_left 4 q2_le)
          linarith
        exact Sapprox L (by omega) (by omega) _ _ (Nat.one_le_iff_ne_zero.mpr (qj_ne_zero q20 jj))
          hb (aj_coprime q20 jj) (2 * β) h2β)
    rw [v_sub_v (by omega), a2_div_q2 q0] at this
    rw [show 2 * ((a : ℝ) / q + β) = 2 * ((a : ℝ) / q) + 2 * β by ring]
    unfold kappa2
    linarith
  · have h := h2 N (by omega) q hq a (mem_filter.mp ha).2 β hβ
    rw [← hLN] at h
    have : (N : ℝ) / LN ^ D ≤ 2 ^ D * (N : ℝ) / LN ^ D := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (1:ℝ) ≤ 2 ^ D := Real.one_le_rpow (by norm_num) hD
      nlinarith
    linarith

end

end Young.Linear
