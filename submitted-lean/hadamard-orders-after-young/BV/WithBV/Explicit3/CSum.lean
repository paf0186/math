/- Source: claude-lean-analytic, Young/Explicit3/CSum.lean. -/
/-
smaller-full.tex, Appendix A: the weight `w`, the prime sum `C` with weights `(log p) w(p)`,
and the bound for `C` off the arcs of level `T`.
-/
import WithBV.Explicit3.SupC
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Young.Explicit3

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

/-- `w(t) = (η(t/16Y) + η(t/32Y)) / (4 log 2)`. -/
def wt (Y t : ℝ) : ℝ := (eta2 (t / (16 * Y)) + eta2 (t / (32 * Y))) / (4 * Real.log 2)

/-- `C(β) = ∑_p (log p) w(p) e(pβ)`; `w` vanishes above `32Y`. -/
def Csum (Y β : ℝ) : ℂ :=
  ∑ n ∈ range (⌊32 * Y⌋₊ + 1), (((if n.Prime then Real.log n else 0) * wt Y n : ℝ) : ℂ) * ee (β * n)

/-- The same with `Λ(n)` in place of `log p`. -/
def Clam (Y β : ℝ) : ℂ :=
  ∑ n ∈ range (⌊32 * Y⌋₊ + 1), ((Λ n * wt Y n : ℝ) : ℂ) * ee (β * n)

theorem eta2_nonneg (t : ℝ) : 0 ≤ eta2 t := by
  unfold eta2; positivity

theorem eta2_le (t : ℝ) : eta2 t ≤ 4 * Real.log 2 := by
  unfold eta2
  have : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
    max_le (by linarith [abs_nonneg (Real.log (2 * t))]) (Real.log_nonneg (by norm_num))
  linarith

theorem eta2_eq_zero {t : ℝ} (ht : 1 ≤ t) : eta2 t = 0 := by
  unfold eta2
  have h : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by norm_num) (by linarith)
  have h0 : 0 ≤ Real.log (2 * t) := le_trans (Real.log_nonneg (by norm_num)) h
  rw [abs_of_nonneg h0, max_eq_right (by linarith)]
  simp

theorem wt_nonneg (Y t : ℝ) : 0 ≤ wt Y t := by
  unfold wt
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have := eta2_nonneg (t / (16 * Y)); have := eta2_nonneg (t / (32 * Y))
  positivity

theorem wt_le (Y t : ℝ) : wt Y t ≤ 2 := by
  unfold wt
  have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [div_le_iff₀ (by positivity)]
  linarith [eta2_le (t / (16 * Y)), eta2_le (t / (32 * Y))]

/-- `C_Λ(β) = (S_η(β, 16Y) + S_η(β, 32Y)) / (4 log 2)`. -/
theorem Clam_eq {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    Clam Y β = (Seta β (16 * Y) + Seta β (32 * Y)) / (4 * Real.log 2 : ℝ) := by
  have ext : Seta β (16 * Y) =
      ∑ n ∈ range (⌊32 * Y⌋₊ + 1),
        (Λ n : ℂ) * RHDirect.Vinogradov.e (β * n) * (eta2 (n / (16 * Y)) : ℂ) := by
    unfold Seta
    refine sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
    · simp only [mem_range] at hn ⊢
      have : ⌊16 * Y⌋₊ ≤ ⌊32 * Y⌋₊ := Nat.floor_le_floor (by linarith)
      omega
    · simp only [mem_range, not_lt] at hn'
      have h1 : 16 * Y < n := by
        have := Nat.lt_floor_add_one (16 * Y)
        have : ((⌊16 * Y⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
        push_cast at this; linarith
      rw [eta2_eq_zero (by rw [le_div_iff₀ (by positivity)]; linarith)]
      simp
  rw [ext]
  unfold Seta Clam
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun n _ => ?_
  unfold wt
  push_cast
  ring

theorem norm_Clam_off_arc (H : HelfgottWeak) {T : ℕ} {Y α : ℝ} (hY : 1.4e19 ≤ Y)
    (hT : 4001 ≤ Real.log T) (hTY : 2 * Real.log T ≤ Real.log Y)
    (hα : α ∉ Arc T Y) :
    ‖Clam Y (-α)‖ ≤ 35000 * Y * (T : ℝ) ^ (-(1 / 5) : ℝ) := by
  have Y0 : 0 < Y := by linarith
  have l2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have one (c : ℝ) (hc : 16 ≤ c) :
      ‖Seta (-α) (c * Y)‖ ≤ 2004 * (c * Y) * (T : ℝ) ^ (-(1 / 5) : ℝ) := by
    have lc : Real.log Y ≤ Real.log (c * Y) := Real.log_le_log Y0 (by nlinarith)
    exact seta_off_arc H Y0 (by nlinarith) (by nlinarith) (by linarith) hT (by linarith) hα
  have s16 := one 16 (by norm_num)
  have s32 := one 32 (by norm_num)
  rw [Clam_eq Y0, norm_div]
  have Tp : 0 < (T : ℝ) ^ (-(1 / 5) : ℝ) := by
    have : (0 : ℝ) < T := by
      by_contra h; push_neg at h
      have : (T : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      rw [this, Real.log_zero] at hT; linarith
    positivity
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc ‖Seta (-α) (16 * Y) + Seta (-α) (32 * Y)‖
      ≤ ‖Seta (-α) (16 * Y)‖ + ‖Seta (-α) (32 * Y)‖ := norm_add_le _ _
    _ ≤ 2004 * (16 * Y) * (T : ℝ) ^ (-(1 / 5) : ℝ) + 2004 * (32 * Y) * (T : ℝ) ^ (-(1 / 5) : ℝ) :=
        add_le_add s16 s32
    _ ≤ 35000 * Y * (T : ℝ) ^ (-(1 / 5) : ℝ) * (4 * Real.log 2) := by
        have : 0 < Y * (T : ℝ) ^ (-(1 / 5) : ℝ) := by positivity
        nlinarith

/-- Removing the prime powers: `|C(β) - C_Λ(β)| ≤ 2 (ψ(32Y) - θ(32Y))`. -/
theorem norm_Csum_sub_Clam {Y : ℝ} (hY : 1 ≤ Y) (β : ℝ) :
    ‖Csum Y β - Clam Y β‖ ≤ 4 * Real.sqrt (32 * Y) * Real.log (32 * Y) := by
  set N := ⌊32 * Y⌋₊
  unfold Csum Clam
  rw [← sum_sub_distrib]
  have each : ∀ n ∈ range (N + 1),
      ‖(((if n.Prime then Real.log n else 0) * wt Y n : ℝ) : ℂ) * ee (β * n) -
          ((Λ n * wt Y n : ℝ) : ℂ) * ee (β * n)‖ ≤
        2 * (Λ n - if n.Prime then Real.log n else 0) := by
    intro n _
    rw [← sub_mul, norm_mul, RHDirect.Vinogradov.norm_e, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (wt_nonneg Y n)]
    have d : 0 ≤ Λ n - if n.Prime then Real.log n else 0 := by
      split_ifs with hp
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]; simp
      · simpa using ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_sub_comm, abs_of_nonneg d]
    nlinarith [wt_le Y n]
  refine (norm_sum_le _ _).trans ((sum_le_sum each).trans ?_)
  rw [← mul_sum, sum_sub_distrib]
  have hR : range (N + 1) = insert 0 (Ioc 0 N) := by
    ext n; simp only [mem_range, mem_insert, mem_Ioc]; omega
  have z0 : (0 : ℕ) ∉ Ioc 0 N := by simp
  rw [hR, sum_insert z0, sum_insert z0]
  simp only [ArithmeticFunction.map_zero, Nat.not_prime_zero, if_false, zero_add]
  have psi_eq : ∑ n ∈ Ioc 0 N, Λ n = Chebyshev.psi (32 * Y) := rfl
  have theta_eq : ∑ n ∈ Ioc 0 N, (if n.Prime then Real.log n else 0) =
      Chebyshev.theta (32 * Y) := by
    unfold Chebyshev.theta; rw [sum_filter]
  rw [psi_eq, theta_eq]
  have := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : (1 : ℝ) ≤ 32 * Y)
  have := le_abs_self (Chebyshev.psi (32 * Y) - Chebyshev.theta (32 * Y))
  linarith

/-- smaller-full.tex, Appendix A: `sup_{α ∉ 𝒜(T)} |C(-α)| ≤ 10⁵ Y T^{-1/5}` (the paper states
`10⁸`), for `Y ≥ 1.4·10¹⁹`, `log T ≥ 4001` and `T² ≤ Y`, from `HelfgottWeak`. -/
theorem norm_Csum_off_arc (H : HelfgottWeak) {T : ℕ} {Y α : ℝ} (hY : 1.4e19 ≤ Y)
    (hT : 4001 ≤ Real.log T) (hTY : 2 * Real.log T ≤ Real.log Y) (hα : α ∉ Arc T Y) :
    ‖Csum Y (-α)‖ ≤ 100000 * Y * (T : ℝ) ^ (-(1 / 5) : ℝ) := by
  have Y0 : 0 < Y := by linarith
  have T0 : (0 : ℝ) < T := by
    by_contra h; push_neg at h
    have : (T : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hT; linarith
  have c1 := norm_Clam_off_arc H hY hT hTY hα
  have c2 := norm_Csum_sub_Clam (by linarith : (1 : ℝ) ≤ Y) (-α)
  set L := Real.log Y
  have L0 : 8002 ≤ L := by linarith
  set M := Real.log (32 * Y)
  have hM : M = Real.log 32 + L := Real.log_mul (by norm_num) Y0.ne'
  have l32 : Real.log 32 ≤ 4 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have l32' : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hs : Real.sqrt (32 * Y) = Real.exp (M / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    show Real.exp (Real.log (32 * Y) * (1 / 2)) = Real.exp (Real.log (32 * Y) / 2)
    ring_nf
  have hYT : Y * (T : ℝ) ^ (-(1 / 5) : ℝ) = Real.exp (L - Real.log T / 5) := by
    rw [Real.rpow_def_of_pos T0, ← Real.exp_log Y0, ← Real.exp_add]
    congr 1; ring
  have Mexp : M ≤ Real.exp (0.3 * L) := by
    have := Real.pow_div_factorial_le_exp (0.3 * L) (by positivity) 2
    norm_num [Nat.factorial] at this
    nlinarith
  have small : 4 * Real.sqrt (32 * Y) * M ≤ Y * (T : ℝ) ^ (-(1 / 5) : ℝ) := by
    rw [hs, hYT]
    have M0 : 0 ≤ M := by rw [hM]; linarith
    calc 4 * Real.exp (M / 2) * M ≤ 4 * Real.exp (0.5 * L + 2) * Real.exp (0.3 * L) := by
          gcongr
          rw [hM]; linarith
      _ = Real.exp (0.8 * L + 2) * 4 := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (0.8 * L + 2) * Real.exp (0.1 * L - 2) := by
          gcongr
          have := Real.add_one_le_exp (0.1 * L - 2); linarith
      _ = Real.exp (0.9 * L) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (L - Real.log T / 5) := by
          rw [Real.exp_le_exp]; linarith
  calc ‖Csum Y (-α)‖ = ‖(Csum Y (-α) - Clam Y (-α)) + Clam Y (-α)‖ := by rw [sub_add_cancel]
    _ ≤ ‖Csum Y (-α) - Clam Y (-α)‖ + ‖Clam Y (-α)‖ := norm_add_le _ _
    _ ≤ Y * (T : ℝ) ^ (-(1 / 5) : ℝ) + 35000 * Y * (T : ℝ) ^ (-(1 / 5) : ℝ) := by linarith
    _ ≤ 100000 * Y * (T : ℝ) ^ (-(1 / 5) : ℝ) := by
        have : 0 < Y * (T : ℝ) ^ (-(1 / 5) : ℝ) := by positivity
        nlinarith

end

end Young.Explicit3
