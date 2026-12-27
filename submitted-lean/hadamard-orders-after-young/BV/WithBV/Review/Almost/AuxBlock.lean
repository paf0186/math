/- Source: claude-young-review, Review/Almost/AuxBlock.lean. -/
import WithBV.Review.Published
import Mathlib.NumberTheory.Chebyshev

/-!
# Primes `p = 1 mod D` in `(V, 4V]` (almost.tex Section 6)

From Siegel-Walfisz and Chebyshev's bounds: for large `V` and
`2 <= D <= log V`, `sum_{V < p <= 4V, p = 1 mod D} 1/p >= 1/(8 D log 4V)`.
-/

open Finset Real Filter Chebyshev

namespace Review.Almost

open Classical in
noncomputable def thetaD (y D : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % D = 1), log p

open Classical in
noncomputable def blk (V D : ℕ) : Finset ℕ := (Ioc V (4 * V)).filter fun p => p.Prime ∧ p % D = 1

theorem Icc_one_eq_Ioc (y : ℕ) : Icc 1 y = Ioc 0 y := by
  ext n; simp only [mem_Icc, mem_Ioc]; omega

theorem psiN_eq (y : ℕ) : Review.Published.psiN y = ψ y := by
  unfold Review.Published.psiN psi; rw [Nat.floor_natCast, Icc_one_eq_Ioc]

theorem one_eq_cast_iff {D n : ℕ} (hD : 2 ≤ D) : (1 : ZMod D) = (n : ZMod D) ↔ n % D = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < D)]
  exact eq_comm

/-- `psi(y; D, 1) <= theta_D(y) + (psi(y) - theta(y))`. -/
theorem psiAP_le (y D : ℕ) (hD : 2 ≤ D) :
    Review.Published.psiAP y D 1 ≤ thetaD y D + (ψ y - θ y) := by
  classical
  have hψθ : ψ y - θ y = ∑ n ∈ Icc 1 y, if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
    rw [← psiN_eq]
    unfold Review.Published.psiN theta
    rw [Nat.floor_natCast, ← Icc_one_eq_Ioc, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; ring
    · ring
  unfold Review.Published.psiAP thetaD
  rw [hψθ, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  simp only [one_eq_cast_iff hD]
  by_cases hm : n % D = 1
  · by_cases hp : n.Prime
    · simp [hm, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hm, hp]
  · have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    by_cases hp : n.Prime <;> simp [hm, hp, this]

/-- `theta_D(y) <= psi(y; D, 1)`. -/
theorem thetaD_le (y D : ℕ) (hD : 2 ≤ D) : thetaD y D ≤ Review.Published.psiAP y D 1 := by
  classical
  unfold Review.Published.psiAP thetaD
  rw [sum_filter]
  refine sum_le_sum fun n _ => ?_
  simp only [one_eq_cast_iff hD]
  by_cases hm : n % D = 1
  · by_cases hp : n.Prime
    · simp [hm, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hm, hp, ArithmeticFunction.vonMangoldt_nonneg]
  · have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    by_cases hp : n.Prime <;> simp [hm, hp, this]

/-- The block sum of `1/p` is at least `(theta_D(4V) - theta_D(V)) / (4V log 4V)`. -/
theorem blk_recip_ge (V D : ℕ) (hV : 1 ≤ V) :
    (thetaD (4 * V) D - thetaD V D) / (4 * V * log (4 * V)) ≤ ∑ p ∈ blk V D, 1 / (p : ℝ) := by
  classical
  have split : thetaD (4 * V) D = thetaD V D + ∑ p ∈ blk V D, log p := by
    unfold thetaD blk
    rw [← sum_union]
    · congr 1
      ext p; simp only [mem_filter, mem_Icc, mem_Ioc, mem_union]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        by_cases h : p ≤ V
        · exact Or.inl ⟨⟨a, h⟩, c⟩
        · exact Or.inr ⟨⟨by omega, b⟩, c⟩
      · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩)
        · exact ⟨⟨a, by omega⟩, c⟩
        · exact ⟨⟨by omega, b⟩, c⟩
    · rw [disjoint_left]; intro p h1 h2
      simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
  rw [split, add_sub_cancel_left, sum_div]
  have V4 : (1 : ℝ) < 4 * V := by
    have : (1 : ℝ) ≤ V := by exact_mod_cast hV
    linarith
  have l4 : 0 < log (4 * (V : ℝ)) := log_pos V4
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpI, pp, -⟩ := mem_filter.mp hp
  obtain ⟨h1, h2⟩ := mem_Ioc.mp hpI
  have p0 : (0 : ℝ) < p := by exact_mod_cast pp.pos
  have p4 : (p : ℝ) ≤ 4 * V := by exact_mod_cast h2
  have lp : log p ≤ log (4 * V) := log_le_log p0 p4
  have lp0 : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast pp.one_lt.le)
  rw [div_le_div_iff₀ (by positivity) p0, one_mul]
  calc log (p : ℝ) * p ≤ log (4 * V) * (4 * V) := mul_le_mul lp p4 p0.le l4.le
    _ = 4 * V * log (4 * V) := by ring

/-- `exp(l/2) >= l^6 / 46080` for `l >= 0`. -/
theorem exp_half_ge (l : ℝ) (hl : 0 ≤ l) : l ^ 6 / 46080 ≤ exp (l / 2) := by
  have := pow_div_factorial_le_exp (l / 2) (by positivity) 6
  have f : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [f] at this
  calc l ^ 6 / 46080 = (l / 2) ^ 6 / 720 := by ring
    _ ≤ _ := this

theorem sw_small (c C l V : ℝ) (hc : 0 < c) (hC : 0 < C) (hl : 720 * C / c ^ 4 ≤ l) (l0 : 0 < l)
    (V0 : 0 ≤ V) : 5 * C * V * exp (-(c * sqrt l)) ≤ V / (6 * l) := by
  have c4 : 0 < c ^ 4 := by positivity
  have cs : 0 ≤ c * sqrt l := by positivity
  have e4 := pow_div_factorial_le_exp (c * sqrt l) cs 4
  have f : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  have s4 : (c * sqrt l) ^ 4 = c ^ 4 * l ^ 2 := by
    rw [mul_pow, show sqrt l ^ 4 = (sqrt l ^ 2) ^ 2 by ring, sq_sqrt l0.le]
  rw [f, s4] at e4
  have hb : 720 * C ≤ c ^ 4 * l := by rw [div_le_iff₀ c4] at hl; linarith
  have key : 30 * C * l ≤ exp (c * sqrt l) := by
    have : 30 * C * l ≤ c ^ 4 * l ^ 2 / 24 := by
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_right hb l0.le
      nlinarith
    linarith
  have ep := exp_pos (c * sqrt l)
  rw [exp_neg, le_div_iff₀ (by positivity)]
  calc 5 * C * V * (exp (c * sqrt l))⁻¹ * (6 * l) = V * (30 * C * l) / exp (c * sqrt l) := by
        field_simp; ring
    _ ≤ V * exp (c * sqrt l) / exp (c * sqrt l) := by gcongr
    _ = V := by field_simp

theorem big_sqrt (l V : ℝ) (hl : 1000000 ≤ l) (hV : sqrt V = exp (l / 2)) :
    100000 * l ^ 3 ≤ sqrt V := by
  have e6 := exp_half_ge l (by linarith)
  have : (1000000 : ℝ) ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by norm_num) hl 3
  have h3 : 0 ≤ l ^ 3 := by positivity
  have : 100000 * l ^ 3 ≤ l ^ 6 / 46080 := by
    rw [le_div_iff₀ (by norm_num), show l ^ 6 = l ^ 3 * l ^ 3 by ring]
    nlinarith
  rw [hV]; linarith

theorem small_log (l V : ℝ) (l1 : 2 ≤ l) (big : 100000 * l ^ 3 ≤ sqrt V) (V0 : 0 ≤ V)
    (log4 : log 4 ≤ 2) (ll : log l ≤ l) :
    2 * log l * (log 4 + l) / log 2 ≤ V / (6 * l) := by
  have l2 := log_two_gt_d9
  have lln : 0 ≤ log l := log_nonneg (by linarith)
  have a : 2 * log l * (log 4 + l) / log 2 ≤ 6 * l ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : log l * (log 4 + l) ≤ l * (2 * l) := mul_le_mul ll (by linarith) (by positivity) (by linarith)
    nlinarith
  have b : 6 * l ^ 2 ≤ V / (6 * l) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : sqrt V * sqrt V = V := mul_self_sqrt V0
    have s0 : 0 ≤ 100000 * l ^ 3 := by positivity
    have := mul_le_mul big big s0 (sqrt_nonneg _)
    have : 36 * l ^ 3 ≤ (100000 * l ^ 3) * (100000 * l ^ 3) := by
      have h1 : (1 : ℝ) ≤ l ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith
  linarith

theorem small_sqrt (l V : ℝ) (l1 : 2 ≤ l) (big : 100000 * l ^ 3 ≤ sqrt V) (V0 : 0 ≤ V)
    (log4 : log 4 ≤ 2) : 2 * sqrt (4 * V) * (log 4 + l) ≤ V / (6 * l) := by
  have s4 : sqrt (4 * V) = 2 * sqrt V := by
    rw [sqrt_mul (by norm_num), show sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  rw [s4, le_div_iff₀ (by positivity)]
  have sV0 : 0 ≤ sqrt V := sqrt_nonneg _
  have hsq : sqrt V * sqrt V = V := mul_self_sqrt V0
  have a : 2 * (2 * sqrt V) * (log 4 + l) * (6 * l) ≤ 48 * l ^ 2 * sqrt V := by
    have : log 4 + l ≤ 2 * l := by linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 24 * l * sqrt V by positivity)
    nlinarith
  have b : 48 * l ^ 2 ≤ sqrt V := by
    have h1 : l ^ 2 ≤ l ^ 3 := by nlinarith
    nlinarith
  have := mul_le_mul_of_nonneg_right b sV0
  nlinarith

theorem cheb_block (V : ℝ) (hV : 1 ≤ V) (l : ℝ) (hl : l = log V) (l1 : 2 ≤ l)
    (big : 100000 * l ^ 3 ≤ sqrt V) (n : ℕ) (hn : (n : ℝ) = V) : V ≤ ψ (4 * V) - ψ V := by
  have Vp : 0 < V := by linarith
  have g := psi_ge (4 * n)
  have u := psi_le hV
  push_cast at g
  rw [hn] at g
  have l5 : log (5 : ℝ) ≤ 2 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := exp_one_gt_d9
    have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [e]; nlinarith
  have l4V : log (4 * V + 1) ≤ 2 * l := by
    have : log (4 * V + 1) ≤ log (5 * V) := log_le_log (by positivity) (by linarith)
    rw [log_mul (by norm_num) Vp.ne', ← hl] at this
    linarith
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have l2 := log_two_gt_d9
  have sV : sqrt V * sqrt V = V := mul_self_sqrt Vp.le
  have sV0 : 0 ≤ sqrt V := sqrt_nonneg _
  have s1 : 1 ≤ sqrt V := by nlinarith
  have hl3 : l ≤ l ^ 3 := by
    have : 1 ≤ l ^ 2 := by nlinarith
    nlinarith
  have k1 : 4 * l ≤ 0.38 * sqrt V := by linarith
  have k2 : 4 * l * sqrt V ≤ 0.38 * V := by
    have := mul_le_mul_of_nonneg_right k1 sV0
    nlinarith
  have k3 : 2 * l ≤ 2 * sqrt V * l := by nlinarith
  rw [← hl, hlog4] at u
  nlinarith

/-- Size facts for the block bound, eventually in `V`. -/
theorem ev_blk (c C : ℝ) (hc : 0 < c) (hC : 0 < C) : ∀ᶠ V : ℕ in atTop,
    2 ≤ log (V : ℝ) ∧
    5 * C * V * exp (-(c * sqrt (log V))) ≤ V / (6 * log V) ∧
    2 * log (log (V : ℝ)) * log (4 * V) / log 2 ≤ V / (6 * log V) ∧
    2 * sqrt (4 * V) * log (4 * V) ≤ V / (6 * log V) ∧
    (V : ℝ) ≤ ψ (4 * V) - ψ V := by
  have tl : Tendsto (fun V : ℕ => log (V : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tl.eventually_ge_atTop (max 1000000 (720 * C / c ^ 4)),
    eventually_ge_atTop 1] with V hl hV1
  set l := log (V : ℝ)
  have Vp : (0 : ℝ) < V := by exact_mod_cast hV1
  have hVe : (V : ℝ) = exp l := (exp_log Vp).symm
  have l1000 : (1000000 : ℝ) ≤ l := le_trans (le_max_left _ _) hl
  have lC : 720 * C / c ^ 4 ≤ l := le_trans (le_max_right _ _) hl
  have l0 : 0 < l := by linarith
  have log4 : log (4 * (V : ℝ)) = log 4 + l := log_mul (by norm_num) Vp.ne'
  have log4le : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := log_two_lt_d9; push_cast; linarith
  have ll : log l ≤ l := (log_le_sub_one_of_pos l0).trans (by linarith)
  have sqV : sqrt (V : ℝ) = exp (l / 2) := by
    rw [hVe, sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le, ← exp_add]; ring_nf
  have big := big_sqrt l V l1000 sqV
  refine ⟨by linarith, sw_small c C l V hc hC lC l0 Vp.le, ?_, ?_,
    cheb_block V (by exact_mod_cast hV1) l rfl (by linarith) big V rfl⟩
  · rw [log4]; exact small_log l V (by linarith) big Vp.le log4le ll
  · rw [log4]; exact small_sqrt l V (by linarith) big Vp.le log4le

/-- The block bound: for large `V` and `2 <= D <= log V`,
`sum_{p in (V, 4V], p = 1 mod D} 1/p >= 1/(8 D log 4V)`. -/
theorem blk_bound (sw : Review.Published.SiegelWalfiszAP) : ∀ᶠ V : ℕ in atTop,
    ∀ D : ℕ, 2 ≤ D → (D : ℝ) ≤ log V → 1 / (8 * D * log (4 * V)) ≤ ∑ p ∈ blk V D, 1 / (p : ℝ) := by
  obtain ⟨c, hc, sw1⟩ := sw
  obtain ⟨C, hC, hsw⟩ := sw1 1 one_pos
  filter_upwards [ev_blk c C hc hC, eventually_ge_atTop 2] with V ⟨hl, h1, h2, h3, h4⟩ hV2 D hD hDl
  have : NeZero D := ⟨by omega⟩
  have Vp : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have l0 : 0 < log (V : ℝ) := by linarith
  have l4 : log (V : ℝ) ≤ log (4 * V) := log_le_log Vp (by linarith)
  have sw4 := hsw (1 : (ZMod D)ˣ) (x := 4 * V) (by omega) (by push_cast; rw [Real.rpow_one]; linarith)
  have swV := hsw (1 : (ZMod D)ˣ) (x := V) hV2 (by rw [Real.rpow_one]; exact hDl)
  rw [Units.val_one] at sw4 swV
  rw [psiN_eq] at sw4 swV
  push_cast at sw4 swV
  have a1 := psiAP_le (4 * V) D hD
  have a2 := thetaD_le V D hD
  have V1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
  have pst := psi_sub_theta_le (x := 4 * (V : ℝ)) (by linarith)
  push_cast at a1 pst
  have tot : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have totD : (D.totient : ℝ) ≤ D := by exact_mod_cast Nat.totient_le D
  have Dp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  -- error terms
  have lD : log (D : ℝ) ≤ log (log V) := log_le_log Dp hDl
  have e1 : rexp (-(c * sqrt (log (4 * V)))) ≤ rexp (-(c * sqrt (log V))) := by
    apply exp_le_exp.mpr
    have := sqrt_le_sqrt l4
    nlinarith
  have E4 : |Review.Published.psiAP (4 * V) D 1 - ψ (4 * V) / D.totient| ≤
      4 * C * V * rexp (-(c * sqrt (log V))) + log (log V) * log (4 * V) / log 2 := by
    refine sw4.trans ?_
    have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have : log D * log (4 * V) / log 2 ≤ log (log V) * log (4 * V) / log 2 := by
      apply div_le_div_of_nonneg_right _ l2.le
      exact mul_le_mul_of_nonneg_right lD (by linarith)
    have : C * (4 * V * rexp (-(c * sqrt (log (4 * V))))) ≤ 4 * C * V * rexp (-(c * sqrt (log V))) := by
      calc C * (4 * V * rexp (-(c * sqrt (log (4 * V))))) =
            (4 * C * V) * rexp (-(c * sqrt (log (4 * V)))) := by ring
        _ ≤ (4 * C * V) * rexp (-(c * sqrt (log V))) :=
            mul_le_mul_of_nonneg_left e1 (by positivity)
    linarith
  have EV : |Review.Published.psiAP V D 1 - ψ V / D.totient| ≤
      C * V * rexp (-(c * sqrt (log V))) + log (log V) * log (4 * V) / log 2 := by
    refine swV.trans ?_
    have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have : log D * log V / log 2 ≤ log (log V) * log (4 * V) / log 2 := by
      apply div_le_div_of_nonneg_right _ l2.le
      have := log_nonneg (show (1 : ℝ) ≤ log V by linarith)
      exact mul_le_mul lD l4 l0.le this
    nlinarith
  -- theta block
  have block : (V : ℝ) / (2 * D) ≤ thetaD (4 * V) D - thetaD V D := by
    have mt : (V : ℝ) / D ≤ (ψ (4 * V) - ψ V) / D.totient := by
      rw [div_le_div_iff₀ Dp tot]; nlinarith
    have small : 4 * C * V * rexp (-(c * sqrt (log V))) + log (log V) * log (4 * V) / log 2 +
        (C * V * rexp (-(c * sqrt (log V))) + log (log V) * log (4 * V) / log 2) +
        2 * sqrt (4 * V) * log (4 * V) ≤ V / (2 * D) := by
      have : (V : ℝ) / (2 * log V) ≤ V / (2 * D) :=
        div_le_div_of_nonneg_left Vp.le (by positivity) (by linarith)
      have e3 : (V : ℝ) / (6 * log V) * 3 = V / (2 * log V) := by field_simp; ring
      have sum3 := add_le_add (add_le_add h1 h2) h3
      have eq : 4 * C * V * rexp (-(c * sqrt (log V))) + log (log V) * log (4 * V) / log 2 +
          (C * V * rexp (-(c * sqrt (log V))) + log (log V) * log (4 * V) / log 2) +
          2 * sqrt (4 * V) * log (4 * V) = 5 * C * V * rexp (-(c * sqrt (log V))) +
          2 * log (log (V : ℝ)) * log (4 * V) / log 2 + 2 * sqrt (4 * V) * log (4 * V) := by ring
      rw [eq]
      linarith
    have ab1 := (abs_le.mp E4).1
    have ab2 := (abs_le.mp EV).2
    have : (ψ (4 * V) - ψ V) / D.totient = ψ (4 * V) / D.totient - ψ V / D.totient := by ring
    have : (V : ℝ) / D - V / (2 * D) = V / (2 * D) := by field_simp; ring
    linarith
  -- block sum of 1/p
  have hb := blk_recip_ge V D (by omega)
  have L4 : 0 < log (4 * (V : ℝ)) := by linarith
  refine le_trans ?_ hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (1 : ℝ) * (4 * V * log (4 * V)) = (V / (2 * D)) * (8 * D * log (4 * V)) := by
    field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right block (by positivity)

end Review.Almost
