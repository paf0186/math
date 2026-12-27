/- Source: claude-review-four, Young/Review/Recip.lean. -/
import WithBV.SiegelWalfiszAP
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reciprocal sums of primes `p = 1 mod 2^j` from Siegel-Walfisz

Uses `Young.Analytic.siegelWalfiszAP` (claude-lean-analytic, from
kimihiro64/bombieri-vinogradov, Apache-2.0) and Mathlib's Chebyshev
bounds. On each interval `(t, 4t]`, Siegel-Walfisz and Chebyshev give
`sum 1/p >= 1/(8 phi(N) log 4t)`. Summing over `(4^i t0, 4^(i+1) t0]`
is a harmonic sum in `i`, which gives `log log z - log log y` up to a
constant. No error term in the prime number theorem is needed.
-/

open Finset Real Filter
namespace Young.Review.Recip
open scoped Classical

/-- `K (log t)^k <= sqrt t` eventually. -/
theorem polylog_le (k : ℕ) {K : ℝ} (hK : 0 < K) : ∀ᶠ t : ℝ in atTop, K * log t ^ k ≤ √t := by
  have h := (isLittleO_pow_log_id_atTop (n := k)).bound (c := 1/(K*2^k)) (by positivity)
  have h2 := tendsto_sqrt_atTop.eventually (h.and (eventually_gt_atTop 0))
  filter_upwards [h2, eventually_gt_atTop 0] with t ⟨ht, hs⟩ t0
  simp only [id, norm_pow, Real.norm_eq_abs] at ht
  have e : log t = 2 * log √t := by rw [log_sqrt t0.le]; ring
  rw [e, mul_pow]
  have a1 : |log √t| ^ k ≤ 1/(K*2^k) * |√t| := ht
  rw [abs_of_pos hs] at a1
  have : log √t ^ k ≤ |log √t| ^ k := (le_abs_self _).trans_eq (pow_abs _ _).symm
  calc K * (2^k * log √t ^ k) ≤ K * (2^k * (1/(K*2^k) * √t)) := by
        gcongr; exact this.trans a1
    _ = √t := by field_simp

/-- `K (log t)^k <= exp(c sqrt(log t))` eventually. -/
theorem polylog_le_exp (k : ℕ) {K c : ℝ} (_hK : 0 < K) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, K * log t ^ k ≤ exp (c * √(log t)) := by
  have hu := (tendsto_sqrt_atTop.comp tendsto_log_atTop).eventually_ge_atTop
    (K * (2*k+1).factorial / c^(2*k+1) + 1)
  filter_upwards [hu, eventually_ge_atTop (exp 1)] with t hu ht
  simp only [Function.comp_apply] at hu
  have l1 : 1 ≤ log t := by simpa using log_le_log (exp_pos 1) ht
  set u := √(log t) with hudef
  have u0 : 0 ≤ u := sqrt_nonneg _
  have uu : u^2 = log t := sq_sqrt (by linarith)
  have u1 : 1 ≤ u := by nlinarith
  have f0 : (0:ℝ) < (2*k+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have ex := pow_div_factorial_le_exp (x := c*u) (by positivity) (2*k+1)
  rw [← uu, ← pow_mul]
  have big : K * (2*k+1).factorial ≤ c^(2*k+1) * u := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < c^(2*k+1))).mp (by linarith : K * (2*k+1).factorial / c^(2*k+1) ≤ u)
    linarith
  calc K * u^(2*k) ≤ (c^(2*k+1) * u / (2*k+1).factorial) * u^(2*k) := by
        gcongr
        rw [le_div_iff₀ f0]; linarith
    _ = (c*u)^(2*k+1) / (2*k+1).factorial := by rw [mul_pow, pow_succ u]; ring
    _ ≤ _ := ex

open ArithmeticFunction in
theorem psi_eq (x : ℕ) : Young.Analytic.psi x = Chebyshev.psi x := by
  rw [Young.Analytic.psi, Chebyshev.psi, Nat.floor_natCast]
  congr 1

open ArithmeticFunction in
theorem psiAP_eq (x N : ℕ) : Young.Analytic.psiAP x N ((1 : (ZMod N)ˣ) : ZMod N) =
    ∑ n ∈ Ioc 0 x, if (1 : ZMod N) = (n : ZMod N) then Λ n else 0 := by
  rw [Young.Analytic.psiAP, Units.val_one]
  congr 1

theorem cond_iff {N n : ℕ} (hn : 1 ≤ n) : (1 : ZMod N) = (n : ZMod N) ↔ N ∣ n - 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hn]

open ArithmeticFunction in
/-- The progression sum over `(t, 4t]` is the prime part plus at most `ψ - θ`. -/
theorem interval_split (t N : ℕ) :
    Young.Analytic.psiAP (4*t) N ((1 : (ZMod N)ˣ) : ZMod N) -
      Young.Analytic.psiAP t N ((1 : (ZMod N)ˣ) : ZMod N) ≤
    ∑ p ∈ (Ioc t (4*t)).filter (fun p => p.Prime ∧ N ∣ p-1), log (p:ℝ) +
      (Chebyshev.psi ((4*t:ℕ):ℝ) - Chebyshev.theta ((4*t:ℕ):ℝ)) := by
  rw [psiAP_eq, psiAP_eq, ← sum_Ioc_consecutive _ (Nat.zero_le t) (by omega : t ≤ 4*t),
    add_sub_cancel_left, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  have np : ∑ n ∈ Ioc t (4*t), (if ¬n.Prime then Λ n else 0) ≤
      ∑ n ∈ Ioc 0 (4*t), (if ¬n.Prime then Λ n else 0) :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le t))
      fun n _ _ => by split <;> simp
  rw [sum_filter]
  refine le_trans ?_ (add_le_add le_rfl np)
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have n1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  by_cases hp : n.Prime
  · simp only [hp, not_true_eq_false, if_false, add_zero, true_and, vonMangoldt_apply_prime hp,
      cond_iff n1]
    split <;> simp
  · simp only [hp, not_false_eq_true, if_true, false_and, if_false, zero_add]
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg

/-- `sum 1/p >= (sum log p)/(4t log 4t)` on `(t, 4t]`. -/
theorem recip_ge_log (t N : ℕ) (ht : 1 ≤ t) :
    (∑ p ∈ (Ioc t (4*t)).filter (fun p => p.Prime ∧ N ∣ p-1), log (p:ℝ)) / (4*t*log (4*t)) ≤
      ∑ p ∈ (Ioc t (4*t)).filter (fun p => p.Prime ∧ N ∣ p-1), 1/(p:ℝ) := by
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have t4 : (1:ℝ) < 4*t := by linarith
  have l4 : 0 < log (4*t:ℝ) := log_pos t4
  rw [sum_div]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hI, pr, -⟩ := mem_filter.mp hp
  have p1 : (1:ℝ) < p := by exact_mod_cast pr.one_lt
  have p4 : (p:ℝ) ≤ 4*t := by exact_mod_cast (mem_Ioc.mp hI).2
  have lp : log (p:ℝ) ≤ log (4*t) := log_le_log (by linarith) p4
  have lp0 : 0 ≤ log (p:ℝ) := log_nonneg p1.le
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

theorem totient_two_pow {j : ℕ} (hj : 1 ≤ j) : ((2^j : ℕ).totient : ℝ) = 2^(j-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  simp

/-- The Siegel-Walfisz error at `x` is at most `t/(8 log t)` when `t <= x <= 4t`,
`2^j <= log t` and `t` is large. -/
theorem sw_error {C c t x : ℝ} {j : ℕ} (hC : 0 < C) (t0 : 0 < t) (tx : t ≤ x) (x4 : x ≤ 4*t)
    (l2 : 2 ≤ log t) (hj : (2:ℝ)^j ≤ log t) (lx : log x ≤ 2 * log t)
    (e1 : 64*C*log t ≤ exp (c*√(log t))) (e2 : 48*log t^3 ≤ √t) (st : √t ≤ t) (hc : 0 < c) :
    C * (x * exp (-(c * √(log x)))) + log ((2^j : ℕ):ℝ) * log x / log 2 ≤ t/(8*log t) := by
  set ℓ := log t
  have lt : ℓ ≤ log x := log_le_log t0 tx
  have E0 : 0 < exp (c*√ℓ) := exp_pos _
  have ex : exp (-(c * √(log x))) ≤ (exp (c*√ℓ))⁻¹ := by
    rw [← exp_neg]; apply exp_le_exp.mpr
    have := sqrt_le_sqrt lt
    nlinarith
  have b1 : C * (x * exp (-(c * √(log x)))) ≤ t/(16*ℓ) := by
    calc C * (x * exp (-(c * √(log x)))) ≤ C * (4*t * (exp (c*√ℓ))⁻¹) := by gcongr
      _ = 4*C*t / exp (c*√ℓ) := by field_simp
      _ ≤ t/(16*ℓ) := by
          rw [div_le_div_iff₀ E0 (by positivity)]
          nlinarith
  have jl : (j:ℝ) ≤ ℓ := by
    have : (j:ℝ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have l2p : 0 < log (2:ℝ) := log_pos (by norm_num)
  have b2 : log ((2^j : ℕ):ℝ) * log x / log 2 ≤ t/(16*ℓ) := by
    have hlog : log ((2^j : ℕ):ℝ) = j * log 2 := by push_cast; rw [log_pow]
    rw [hlog, show (j:ℝ) * log 2 * log x / log 2 = j * log x by field_simp]
    have h1 : (j:ℝ) * log x ≤ ℓ * (2*ℓ) :=
      mul_le_mul jl lx (by linarith) (by linarith)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have : t/(16*ℓ) + t/(16*ℓ) = t/(8*ℓ) := by field_simp; ring
  linarith

theorem exp_two_gt : (6:ℝ) < exp 2 := by
  have := exp_one_gt_d9
  have e : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  nlinarith

/-- Chebyshev on `(t, 4t]`: `ψ(4t) - ψ(t) >= t` and `ψ(4t) - θ(4t) <= t/(8 log t)`. -/
theorem cheb_facts {t : ℝ} (t0 : 0 < t) (st : √t * √t = t) (s40 : 40 ≤ √t)
    (l2 : 2 ≤ log t) (e4 : 20 * log t ≤ √t) (e3 : 64 * log t^2 ≤ √t) :
    t ≤ Chebyshev.psi (4*t) - Chebyshev.psi t ∧
      Chebyshev.psi (4*t) - Chebyshev.theta (4*t) ≤ t/(8*log t) := by
  set ℓ := log t
  have ψ4 := Chebyshev.psi_ge' (x := 4*t) (by positivity)
  have ψ1 := Chebyshev.psi_le (x := t) (by nlinarith)
  have pt := Chebyshev.psi_sub_theta_le (x := 4*t) (by nlinarith)
  have s4 : √(4*t) = 2*√t := by
    rw [sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]
  rw [s4] at pt
  have l4t : log (4*t) = log 4 + ℓ := log_mul (by norm_num) t0.ne'
  have log4 : log (4:ℝ) < 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; have := log_two_lt_d9; push_cast; linarith
  have log4p : 0 < log (4:ℝ) := log_pos (by norm_num)
  have lsix : log (4*t+2) ≤ 2 + ℓ := by
    have a : log (4*t+2) ≤ log (6*t) := log_le_log (by positivity) (by nlinarith)
    have h6 : log (6*t) = log 6 + ℓ := log_mul (by norm_num) t0.ne'
    have : log (6:ℝ) < 2 := by
      rw [log_lt_iff_lt_exp (by norm_num)]; exact exp_two_gt
    linarith
  have l2v := log_two_gt_d9
  have l4eq : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; push_cast; ring
  have sl : 2*√t*ℓ ≤ t/10 := by nlinarith
  have lt : ℓ ≤ t/20 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have l4le : log (4*t) ≤ 2*ℓ := by linarith
  have : 2*(2*√t)*log (4*t) ≤ 8*ℓ*√t := by nlinarith [sqrt_nonneg t]
  nlinarith

/-- The linear bookkeeping of one interval. -/
theorem assemble {Φ ℓ t A4 A1 P4 P1 S E4 E1 PT : ℝ} (t0 : 0 < t) (Φ1 : 1 ≤ Φ) (Φℓ : Φ ≤ ℓ)
    (a4 : -E4 ≤ A4 - P4/Φ) (a1 : A1 - P1/Φ ≤ E1) (e4 : E4 ≤ t/(8*ℓ)) (e1 : E1 ≤ t/(8*ℓ))
    (pt : PT ≤ t/(8*ℓ)) (sp : A4 - A1 ≤ S + PT) (gap : t ≤ P4 - P1) :
    t/(2*Φ) ≤ S := by
  have tℓ : t/(8*ℓ) ≤ t/(8*Φ) := div_le_div_of_nonneg_left t0.le (by positivity) (by linarith)
  have d : t/Φ ≤ (P4 - P1)/Φ := div_le_div_of_nonneg_right gap (by linarith)
  have e : P4/Φ - P1/Φ = (P4 - P1)/Φ := by ring
  have f : t/(2*Φ) = t/Φ - 3*(t/(8*Φ)) - t/(8*Φ) := by field_simp; ring
  have g : 0 ≤ t/(8*Φ) := by positivity
  linarith

theorem interval : ∃ T0 : ℕ, ∀ t : ℕ, T0 ≤ t → ∀ j : ℕ, 1 ≤ j → (2:ℝ)^j ≤ log (t:ℝ) →
    1/(8*2^(j-1)*log (4*t:ℝ)) ≤
      ∑ p ∈ (Ioc t (4*t)).filter (fun p => p.Prime ∧ 2^j ∣ p-1), 1/(p:ℝ) := by
  obtain ⟨c, hc, sw⟩ := Young.Analytic.siegelWalfiszAP
  obtain ⟨C, hC, h⟩ := sw 1 one_pos
  have ev : ∀ᶠ t : ℝ in atTop, 64*C*log t ^ 1 ≤ exp (c*√(log t)) ∧ 48*log t^3 ≤ √t ∧
      64*log t^2 ≤ √t ∧ 20*log t^1 ≤ √t ∧ exp 2 ≤ t :=
    (polylog_le_exp 1 (by positivity) hc).and ((polylog_le 3 (by norm_num)).and
      ((polylog_le 2 (by norm_num)).and ((polylog_le 1 (by norm_num)).and
        (eventually_ge_atTop _))))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually ev)
  refine ⟨T, fun t tT j j1 hj => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := hT t tT
  simp only [pow_one] at e1 e4
  have t0 : (0:ℝ) < t := (exp_pos 2).trans_le e5
  set ℓ := log (t:ℝ) with hℓ
  have l2 : 2 ≤ ℓ := by simpa using log_le_log (exp_pos 2) e5
  have st : √(t:ℝ) * √t = t := mul_self_sqrt t0.le
  have s40 : 40 ≤ √(t:ℝ) := by nlinarith
  have sqt : √(t:ℝ) ≤ t := by nlinarith
  have tnat : 2 ≤ t := by
    have : (2:ℝ) ≤ t := by nlinarith
    exact_mod_cast this
  have log4 : log (4:ℝ) < 1.39 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; have := log_two_lt_d9; push_cast; linarith
  have log4p : 0 < log (4:ℝ) := log_pos (by norm_num)
  have l4t : log (4*t:ℝ) = log 4 + ℓ := log_mul (by norm_num) t0.ne'
  have l4le : log (4*t:ℝ) ≤ 2*ℓ := by linarith
  have c4 : (((4*t:ℕ)):ℝ) = 4*t := by push_cast; ring
  -- Siegel-Walfisz at 4t and t
  have : NeZero (2^j) := ⟨by positivity⟩
  have hN4 : (((2^j:ℕ)):ℝ) ≤ log (((4*t:ℕ)):ℝ) ^ (1:ℝ) := by
    rw [rpow_one, c4]; push_cast; linarith
  have hN1 : (((2^j:ℕ)):ℝ) ≤ log (t:ℝ) ^ (1:ℝ) := by
    rw [rpow_one]; push_cast; linarith
  have sw4 := h (N := 2^j) 1 (x := 4*t) (by omega) hN4
  have sw1 := h (N := 2^j) 1 (x := t) tnat hN1
  rw [totient_two_pow j1, c4] at sw4
  rw [totient_two_pow j1] at sw1
  have er4 := sw_error hC t0 (by linarith) le_rfl l2 hj l4le e1 e2 sqt hc
  have er1 := sw_error hC t0 le_rfl (by linarith) l2 hj (by linarith) e1 e2 sqt hc
  set Φ : ℝ := 2^(j-1) with hΦ
  have Φ1 : 1 ≤ Φ := one_le_pow₀ (by norm_num)
  have Φj : Φ * 2 = 2^j := by rw [hΦ, ← pow_succ]; congr 1; omega
  have Φℓ : Φ ≤ ℓ := by linarith
  obtain ⟨gap, pts⟩ := cheb_facts t0 st s40 l2 e4 e3
  have split := interval_split t (2^j)
  simp only [psi_eq] at sw4 sw1
  push_cast at sw4 sw1 split er4 er1
  have a4 := (abs_le.mp (sw4.trans er4)).1
  have a1 := (abs_le.mp (sw1.trans er1)).2
  have main := assemble t0 Φ1 Φℓ (by linarith) a1 le_rfl le_rfl pts split gap
  have rg := recip_ge_log t (2^j) (by omega)
  refine le_trans ?_ rg
  have L4 : 0 < log (4*t:ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (4*t*log (4*t:ℝ)) = (t/(2*Φ)) * (8*Φ*log (4*t)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right main (by positivity)

/-- Partial summation in its discrete form: a harmonic sum against `log`. -/
theorem harmonic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) :
    (log (a + (M+1)*b) - log (a + b)) / b ≤ ∑ i ∈ range M, 1/(a + (i+1)*b) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have u0 : 0 < a + (M+1)*b := by positivity
    have step : log (a + (M+1+1)*b) - log (a + (M+1)*b) ≤ b/(a+(M+1)*b) := by
      rw [← log_div (by positivity) u0.ne']
      have := log_le_sub_one_of_pos (x := (a + (M+1+1)*b)/(a+(M+1)*b)) (by positivity)
      have e : (a + (M+1+1)*b)/(a+(M+1)*b) - 1 = b/(a+(M+1)*b) := by field_simp; ring
      linarith
    have e2 : b/(a+(M+1)*b)/b = 1/(a+(M+1)*b) := by field_simp
    have st : (log (a + (M+1+1)*b) - log (a + (M+1)*b))/b ≤ 1/(a+(M+1)*b) := by
      rw [← e2]; exact div_le_div_of_nonneg_right step hb.le
    have e3 : (log (a + ((M+1:ℕ)+1)*b) - log (a+b))/b =
        (log (a + (M+1)*b) - log (a+b))/b + (log (a + (M+1+1)*b) - log (a + (M+1)*b))/b := by
      push_cast; ring
    rw [e3]
    push_cast at ih ⊢
    linarith

noncomputable def g (j p : ℕ) : ℝ := if p.Prime ∧ 2^j ∣ p-1 then 1/(p:ℝ) else 0

theorem g_nonneg (j p : ℕ) : 0 ≤ g j p := by unfold g; split <;> positivity

theorem filter_eq (a b j : ℕ) :
    ∑ p ∈ (Ioc a b).filter (fun p => p.Prime ∧ 2^j ∣ p-1), 1/(p:ℝ) = ∑ p ∈ Ioc a b, g j p :=
  sum_filter _ _

theorem tele (t0 j M : ℕ) :
    ∑ p ∈ Ioc t0 (4^M*t0), g j p = ∑ i ∈ range M, ∑ p ∈ Ioc (4^i*t0) (4*(4^i*t0)), g j p := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ← ih, show 4^(M+1)*t0 = 4*(4^M*t0) by ring]
    exact (sum_Ioc_consecutive _ (Nat.le_mul_of_pos_left _ (by positivity))
      (by omega)).symm

/-- `RecipAP` with explicit constants: primes `p = 1 mod 2^j` in `(y, z]`. -/
theorem recip_lower : ∃ Y0 : ℝ, ∀ y : ℝ, Y0 ≤ y → ∀ z : ℝ, y ≤ z → ∀ j : ℕ, 1 ≤ j →
    (2:ℝ)^j ≤ log y →
    (log (log z) - log (log y) - 2) / (12 * 2^(j-1)) ≤
      ∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter (fun p => p.Prime ∧ 2^j ∣ p-1), 1/(p:ℝ) := by
  obtain ⟨T0, hT⟩ := interval
  refine ⟨max T0 16, fun y hy z yz j j1 hj => ?_⟩
  have y16 : (16:ℝ) ≤ y := le_of_max_le_right hy
  have yT : (T0:ℝ) ≤ y := le_of_max_le_left hy
  have y0 : 0 < y := by linarith
  have z0 : 0 < z := by linarith
  set Φ : ℝ := 2^(j-1) with hΦ
  have Φ1 : 1 ≤ Φ := one_le_pow₀ (by norm_num)
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have log4 : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; push_cast; ring
  have log8 : log (8:ℝ) = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; push_cast; ring
  have log16 : log (16:ℝ) = 4*log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; push_cast; ring
  have ly : 4*log 2 ≤ log y := by rw [← log16]; exact log_le_log (by norm_num) y16
  have lz : log y ≤ log z := log_le_log y0 yz
  have rhs0 : 0 ≤ ∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter (fun p => p.Prime ∧ 2^j ∣ p-1), 1/(p:ℝ) :=
    sum_nonneg fun p _ => by positivity
  set t0 := ⌊y⌋₊ + 1 with ht0
  have t0y : y < t0 := by rw [ht0]; push_cast; exact Nat.lt_floor_add_one y
  have t0y1 : (t0:ℝ) ≤ y + 1 := by rw [ht0]; push_cast; linarith [Nat.floor_le y0.le]
  set n := ⌊z⌋₊ with hn
  have nz : (n:ℝ) ≤ z := Nat.floor_le z0.le
  have zn : z < n + 1 := Nat.lt_floor_add_one z
  -- the bracket
  by_cases hD : log (log z) - log (log y) - 2 ≤ 0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hD (by positivity)) rhs0
  push_neg at hD
  by_cases hq : n / t0 = 0
  · exfalso
    have : n < t0 := by
      rcases Nat.eq_zero_or_pos t0 with h | h
      · omega
      · exact (Nat.div_eq_zero_iff_lt h).mp hq
    have : z < y + 1 + 1 := by
      have : (n:ℝ) + 1 ≤ t0 := by exact_mod_cast this
      linarith
    have lz2 : log z ≤ log (2*y) := log_le_log z0 (by linarith)
    rw [log_mul (by norm_num) y0.ne'] at lz2
    have : log (log z) ≤ log (2 * log y) := log_le_log (by linarith) (by linarith)
    rw [log_mul (by norm_num) (by linarith)] at this
    linarith
  set M := Nat.log 4 (n / t0) with hM
  have up : 4^M * t0 ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 4 hq)).trans (Nat.div_mul_le_self n t0)
  have lo : n < 4^(M+1) * t0 := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) (n / t0)
    have t0p : 0 < t0 := by omega
    exact (Nat.div_lt_iff_lt_mul t0p).mp this
  -- reduce to the telescoped sum
  rw [filter_eq]
  have sub : ∑ p ∈ Ioc t0 (4^M*t0), g j p ≤ ∑ p ∈ Ioc ⌊y⌋₊ n, g j p :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (by omega) up) fun p _ _ => g_nonneg j p
  refine le_trans ?_ sub
  rw [tele]
  have t0R : (2:ℝ) ≤ t0 := by linarith
  have a0 : 0 < log (t0:ℝ) := log_pos (by linarith)
  have b0 : 0 < log (4:ℝ) := log_pos (by norm_num)
  have each : ∀ i ∈ range M, 1/(8*Φ) * (1/(log (t0:ℝ) + (i+1)*log 4)) ≤
      ∑ p ∈ Ioc (4^i*t0) (4*(4^i*t0)), g j p := by
    intro i _
    have ti : T0 ≤ 4^i*t0 := by
      have : (T0:ℝ) < t0 := yT.trans_lt t0y
      have : T0 < t0 := by exact_mod_cast this
      exact this.le.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have cast : (((4^i*t0 : ℕ)):ℝ) = 4^i * t0 := by push_cast; ring
    have lgi : log (((4^i*t0 : ℕ)):ℝ) = i*log 4 + log t0 := by
      rw [cast, log_mul (by positivity) (by positivity), log_pow]
    have hji : (2:ℝ)^j ≤ log (((4^i*t0 : ℕ)):ℝ) := by
      rw [lgi]
      have : log y ≤ log (t0:ℝ) := log_le_log y0 t0y.le
      have : 0 ≤ (i:ℝ) * log 4 := by positivity
      linarith
    have h := hT (4^i*t0) ti j j1 hji
    rw [← filter_eq]
    refine le_trans (le_of_eq ?_) h
    rw [log_mul (by norm_num) (by positivity), lgi]
    field_simp
    ring
  have hs := sum_le_sum each
  rw [← mul_sum] at hs
  refine le_trans ?_ hs
  have hh := harmonic a0 b0 M
  -- bounds on the two logarithms
  have nhalf : z/2 ≤ (n:ℝ) := by linarith
  have big : log z - log 2 < log (t0:ℝ) + (M+1)*log 4 := by
    have : (n:ℝ) < 4^(M+1) * t0 := by exact_mod_cast lo
    have h1 : log (z/2) < log (4^(M+1) * t0 : ℝ) :=
      log_lt_log (by positivity) (by linarith)
    rw [log_div z0.ne' (by norm_num), log_mul (by positivity) (by positivity), log_pow] at h1
    push_cast at h1
    linarith
  have lzpos : 0 < log z - log 2 := by linarith
  have hi : log (log z) - log 2 ≤ log (log (t0:ℝ) + (M+1)*log 4) := by
    have : log z / 2 ≤ log z - log 2 := by linarith
    have := log_le_log (by linarith) (this.trans big.le)
    rwa [log_div (by linarith) (by norm_num)] at this
  have hl : log (log (t0:ℝ) + log 4) ≤ log 2 + log (log y) := by
    have : log (t0:ℝ) + log 4 ≤ 2 * log y := by
      have : log (t0:ℝ) ≤ log (2*y) := log_le_log (by linarith) (by linarith)
      rw [log_mul (by norm_num) y0.ne'] at this
      linarith
    have := log_le_log (by positivity) this
    rwa [log_mul (by norm_num) (by linarith)] at this
  have br : log (log z) - log (log y) - 2 ≤ log (log (t0:ℝ) + (M+1)*log 4) - log (log (t0:ℝ) + log 4) := by
    linarith
  have b4 : log (4:ℝ) ≤ 1.39 := by linarith
  have key : (log (log z) - log (log y) - 2) / (12*Φ) ≤
      1/(8*Φ) * ((log (log (t0:ℝ) + (M+1)*log 4) - log (log (t0:ℝ) + 1*log 4)) / log 4) := by
    rw [one_mul, div_le_iff₀ (by positivity)]
    have q : (log (log z) - log (log y) - 2) / log 4 ≤
        (log (log (t0:ℝ) + (M+1)*log 4) - log (log (t0:ℝ) + log 4)) / log 4 :=
      div_le_div_of_nonneg_right br b0.le
    have r : (log (log z) - log (log y) - 2) / (12*Φ) * (12*Φ) = log (log z) - log (log y) - 2 := by
      field_simp
    have w : 1/(8*Φ) * ((log (log z) - log (log y) - 2) / log 4) * (12*Φ) ≥
        log (log z) - log (log y) - 2 := by
      rw [show 1/(8*Φ) * ((log (log z) - log (log y) - 2) / log 4) * (12*Φ) =
        (log (log z) - log (log y) - 2) * (12 / (8 * log 4)) by field_simp]
      have : 1 ≤ 12 / (8 * log (4:ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    have := mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 1/(8*Φ))
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ 12*Φ)]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using hh

end Young.Review.Recip
