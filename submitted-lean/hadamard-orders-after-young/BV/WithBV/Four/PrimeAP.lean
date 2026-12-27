/- Source: claude-review-four, Young/Review/PrimeAP.lean. -/
import WithBV.SiegelWalfiszAP
import WithBV.PNTAP
import WithBV.Four.Recip

/-!
# `θ(x; N, a)` from Siegel-Walfisz

`|θ(x; N, a) - x/φ(N)| <= C x/(log x)^A` for reduced `a` and
`N <= (log x)^B`, from `Young.Analytic.siegelWalfiszAP` and the prime
number theorem `Young.Analytic.thetaPNT_all` (both claude-lean-analytic).
-/

open Finset Filter Real
open scoped Chebyshev
namespace Young.Review
open scoped Classical

/-- `θ(x; N, a)`: `log p` over primes `p <= x`, `p = a mod N`. -/
noncomputable def thetaAP (x N : ℕ) (a : ZMod N) : ℝ :=
  ∑ n ∈ Icc 1 x, if a = (n : ZMod N) ∧ n.Prime then log (n:ℝ) else 0

open ArithmeticFunction in
theorem psiAP_sub_thetaAP (x N : ℕ) (a : ZMod N) :
    0 ≤ Young.Analytic.psiAP x N a - thetaAP x N a ∧
      Young.Analytic.psiAP x N a - thetaAP x N a ≤ ψ (x:ℝ) - θ (x:ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  unfold Young.Analytic.psiAP thetaAP
  rw [← sum_sub_distrib]
  have e : Icc 1 x = Ioc 0 x := by ext n; simp only [mem_Icc, mem_Ioc]; omega
  rw [e]
  constructor
  · refine sum_nonneg fun n _ => ?_
    by_cases hp : n.Prime
    · by_cases ha : a = (n : ZMod N)
      · simp [ha, hp, vonMangoldt_apply_prime hp]
      · simp [ha]
    · by_cases ha : a = (n : ZMod N)
      · simp [ha, hp, vonMangoldt_nonneg]
      · simp [ha]
  · rw [sum_filter]
    refine sum_le_sum fun n _ => ?_
    by_cases hp : n.Prime
    · by_cases ha : a = (n : ZMod N)
      · simp [ha, hp, vonMangoldt_apply_prime hp]
      · simp [ha, hp]
    · by_cases ha : a = (n : ZMod N)
      · simp [ha, hp]
      · simp [ha, hp, vonMangoldt_nonneg]

theorem ev_small (A : ℕ) (B c : ℝ) (hc : 0 < c) (K : ℝ) : ∀ᶠ x : ℝ in atTop,
    K * (x * exp (-(c * √(log x)))) + B * log x * log x / log 2 + 4 * √x * log x ≤
      x / log x ^ A := by
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have l21 : log 2 < 1 := by have := log_two_lt_d9; linarith
  set ε := log 2 / (9 + 3 * |B|)
  have ε0 : 0 < ε := by positivity
  have e1 := Young.Analytic.exp_le_inv_log_pow hc (A + 1)
  have lo := (isLittleO_log_rpow_rpow_atTop ((A:ℝ) + 3) (by norm_num : (0:ℝ) < 1/2)).bound ε0
  filter_upwards [e1, lo, eventually_ge_atTop (exp 1), tendsto_log_atTop.eventually
    (eventually_ge_atTop (3 * |K| + 1))] with x h1 h2 hx hl
  have x0 : 0 < x := lt_of_lt_of_le (exp_pos 1) hx
  have lx1 : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) hx
  have lx0 : 0 < log x := by linarith
  rw [Real.norm_of_nonneg (rpow_nonneg lx0.le _), Real.norm_of_nonneg (rpow_nonneg x0.le _),
    ← sqrt_eq_rpow, show log x ^ ((A:ℝ) + 3) = log x ^ (A + 3) by norm_cast] at h2
  have sx : √x ≤ x := by
    rw [sqrt_le_left (by linarith)]; nlinarith [add_one_le_exp 1]
  have sxx : √x * √x = x := mul_self_sqrt x0.le
  have p1 : log x ^ (A + 1) ≤ log x ^ (A + 3) := pow_le_pow_right₀ lx1 (by omega)
  have p2 : log x ^ (A + 2) ≤ log x ^ (A + 3) := pow_le_pow_right₀ lx1 (by omega)
  have LA : 0 < log x ^ A := by positivity
  have sq1 : (log x) ^ ((1:ℝ)/10) ≤ √(log x) := by
    rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le lx1 (by norm_num)
  have ex : exp (-(c * √(log x))) ≤ 1 / log x ^ (A + 1) := by
    refine le_trans (exp_le_exp.mpr ?_) h1
    nlinarith [mul_le_mul_of_nonneg_left sq1 hc.le]
  set W := x / log x ^ A
  have W0 : 0 < W := by positivity
  have hW : W * log x ^ A = x := by simp only [W]; field_simp
  have t1 : K * (x * exp (-(c * √(log x)))) ≤ W / 3 := by
    have a : K * (x * exp (-(c * √(log x)))) ≤ |K| * (x / log x ^ (A + 1)) := by
      calc K * (x * exp (-(c * √(log x)))) ≤ |K| * (x * exp (-(c * √(log x)))) :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| * (x * (1 / log x ^ (A + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ex x0.le) (abs_nonneg _)
        _ = _ := by ring
    have b : x / log x ^ (A + 1) = W / log x := by simp only [W]; rw [pow_succ, div_div]
    rw [b] at a
    refine a.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ lx0 (by norm_num)]
    nlinarith
  have ε9 : 12 * ε ≤ 1 := by
    have := log_two_lt_d9
    simp only [ε]; rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith [abs_nonneg B]
  have q2 : log x ^ 2 ≤ ε * W := by
    have q0 : log x ^ 2 * log x ^ A ≤ (ε * W) * log x ^ A := by
      rw [mul_assoc, hW, ← pow_add, add_comm]
      nlinarith [mul_le_mul_of_nonneg_left sx ε0.le]
    exact le_of_mul_le_mul_right q0 LA
  have t2 : B * log x * log x / log 2 ≤ W / 3 := by
    have a : B * log x * log x / log 2 ≤ |B| * log x ^ 2 / log 2 := by
      rw [div_le_div_iff_of_pos_right l2, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg _)
    have b : |B| * log x ^ 2 / log 2 ≤ |B| * (ε * W) / log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q2 (abs_nonneg B)) l2.le
    have c : |B| * (ε * W) / log 2 = W * (|B| / (9 + 3 * |B|)) := by
      simp only [ε]; field_simp
    have d : |B| / (9 + 3 * |B|) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc _ ≤ _ := a.trans b
      _ = _ := c
      _ ≤ W * (1/3) := mul_le_mul_of_nonneg_left d W0.le
      _ = W / 3 := by ring
  have t3 : 4 * √x * log x ≤ W / 3 := by
    have q1 : log x * log x ^ A ≤ ε * √x := by
      rw [← pow_succ']; nlinarith
    have : (4 * √x * log x) * log x ^ A ≤ (W / 3) * log x ^ A := by
      have e : W / 3 * log x ^ A = x / 3 := by rw [div_mul_eq_mul_div, hW]
      rw [e]
      calc (4 * √x * log x) * log x ^ A = 4 * √x * (log x * log x ^ A) := by ring
        _ ≤ 4 * √x * (ε * √x) := mul_le_mul_of_nonneg_left q1 (by positivity)
        _ = 4 * ε * (√x * √x) := by ring
        _ = 4 * ε * x := by rw [sxx]
        _ ≤ x / 3 := by nlinarith
    exact le_of_mul_le_mul_right this LA
  linarith

/-- `|θ(x; N, a) - x/φ(N)| <= C x/(log x)^A` for reduced `a`, `N <= (log x)^B`. -/
theorem thetaAP_asymp (A : ℕ) (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N], (N:ℝ) ≤ log x ^ B → ∀ a : (ZMod N)ˣ,
      |thetaAP x N a - x / N.totient| ≤ C * x / log x ^ A := by
  obtain ⟨c, hc, sw⟩ := Young.Analytic.siegelWalfiszAP
  obtain ⟨Csw, hCsw, hsw⟩ := sw B hB
  obtain ⟨E, E0, hE⟩ := Young.Analytic.thetaPNT_all A
  refine ⟨E + 1, by linarith, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (ev_small A B c hc Csw),
    eventually_ge_atTop 3] with x hx x3 N _ hN a
  have x3r : (3:ℝ) ≤ x := by exact_mod_cast x3
  have x0 : (0:ℝ) < x := by linarith
  have lx0 : 0 < log (x:ℝ) := log_pos (by linarith)
  have N1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have φ1 : (1:ℝ) ≤ N.totient := by exact_mod_cast Nat.totient_pos.mpr N1
  have φ0 : (0:ℝ) < N.totient := by linarith
  have s := hsw a (by omega : 2 ≤ x) hN
  rw [Recip.psi_eq] at s
  obtain ⟨p0, p1⟩ := psiAP_sub_thetaAP x N (a : ZMod N)
  have ps := Chebyshev.psi_sub_theta_le (x := (x:ℝ)) (by linarith)
  have te := hE x (by linarith)
  have lN : log (N:ℝ) ≤ B * log x := by
    have N1r : (1:ℝ) ≤ N := by exact_mod_cast N1
    calc log (N:ℝ) ≤ log (log x ^ B) := log_le_log (by linarith) hN
      _ = B * log (log x) := log_rpow lx0 B
      _ ≤ B * log x := by
          refine mul_le_mul_of_nonneg_left ?_ hB.le
          have := log_le_sub_one_of_pos lx0; linarith
  have swb : |Young.Analytic.psiAP x N a - ψ (x:ℝ) / N.totient| ≤
      Csw * (x * exp (-(c * √(log x)))) + B * log x * log x / log 2 := by
    refine s.trans (add_le_add le_rfl ?_)
    have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
    rw [div_le_div_iff_of_pos_right l2]
    exact mul_le_mul_of_nonneg_right lN lx0.le
  have d1 : |(ψ (x:ℝ) - θ (x:ℝ)) / N.totient| ≤ 2 * √x * log x := by
    rw [abs_div, abs_of_pos φ0, abs_of_nonneg (by linarith), div_le_iff₀ φ0]
    nlinarith [sqrt_nonneg (x:ℝ)]
  have d2 : |(θ (x:ℝ) - x) / N.totient| ≤ E * x / log x ^ A := by
    rw [abs_div, abs_of_pos φ0, div_le_iff₀ φ0]
    have : 0 ≤ E * x / log x ^ A := by positivity
    nlinarith
  have e : thetaAP x N a - x / N.totient =
      -(Young.Analytic.psiAP x N a - thetaAP x N a) +
      (Young.Analytic.psiAP x N a - ψ (x:ℝ) / N.totient) +
      (ψ (x:ℝ) - θ (x:ℝ)) / N.totient + (θ (x:ℝ) - x) / N.totient := by
    field_simp; ring
  rw [e]
  have h1 : |-(Young.Analytic.psiAP x N a - thetaAP x N a)| ≤ 2 * √x * log x := by
    rw [abs_neg, abs_of_nonneg p0]; linarith
  have tri := abs_add_le (-(Young.Analytic.psiAP x N a - thetaAP x N a) +
      (Young.Analytic.psiAP x N a - ψ (x:ℝ) / N.totient) +
      (ψ (x:ℝ) - θ (x:ℝ)) / N.totient) ((θ (x:ℝ) - x) / N.totient)
  have tri2 := abs_add_le (-(Young.Analytic.psiAP x N a - thetaAP x N a) +
      (Young.Analytic.psiAP x N a - ψ (x:ℝ) / N.totient)) ((ψ (x:ℝ) - θ (x:ℝ)) / N.totient)
  have tri3 := abs_add_le (-(Young.Analytic.psiAP x N a - thetaAP x N a))
      (Young.Analytic.psiAP x N a - ψ (x:ℝ) / N.totient)
  have : (E + 1) * x / log x ^ A = E * x / log x ^ A + x / log x ^ A := by ring
  rw [this]
  linarith

end Young.Review
