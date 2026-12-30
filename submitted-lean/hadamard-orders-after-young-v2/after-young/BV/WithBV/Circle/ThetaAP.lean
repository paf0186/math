/- Source: claude-lean-analytic, ThetaAP.lean. -/
/-
Siegel-Walfisz for `θ(x; q, a)` with a log-power error, in the form used by the
major arcs: `|θ(n; q, a) - n/φ(q)| ≤ C n/(log n)^E` for `q ≤ (log n)^A`.
-/
import WithBV.PNTAP
import WithBV.SiegelWalfiszAP
import WithBV.Circle.VinogradovDeps

open Filter Finset Real
open scoped Chebyshev Classical

namespace Young.Circle

open RHDirect

theorem sum_range_succ_eq_Icc (f : ℕ → ℝ) (h0 : f 0 = 0) (n : ℕ) :
    ∑ m ∈ range (n+1), f m = ∑ m ∈ Icc 1 n, f m := by
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

theorem psi_eq (n : ℕ) : Young.Analytic.psi n = ψ n := by
  rw [Young.Analytic.psi, Chebyshev.psi, Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc]; rfl

theorem theta_eq (n : ℕ) : θ n = ∑ m ∈ Icc 1 n, if m.Prime then Real.log m else 0 := by
  rw [Chebyshev.theta, Nat.floor_natCast, sum_filter, ← Finset.Icc_add_one_left_eq_Ioc]; rfl

/-- `0 ≤ ψ(n;q,a) - θ(n;q,a) ≤ ψ(n) - θ(n)`. -/
theorem psiAP_sub_thetaAP (n q a : ℕ) :
    0 ≤ Young.Analytic.psiAP n q (a : ZMod q) - Stage2DirichletAP.chebyshevThetaAP q a n ∧
      Young.Analytic.psiAP n q (a : ZMod q) - Stage2DirichletAP.chebyshevThetaAP q a n ≤
        ψ n - θ n := by
  rw [Stage2DirichletAP.chebyshevThetaAP, Nat.floor_natCast,
    sum_range_succ_eq_Icc _ (by simp [Nat.not_prime_zero]), ← psi_eq, theta_eq,
    Young.Analytic.psiAP, Young.Analytic.psi, ← sum_sub_distrib, ← sum_sub_distrib]
  have hm : ∀ m : ℕ, ((a : ZMod q) = (m : ZMod q)) ↔ m ≡ a [MOD q] := fun m => by
    rw [ZMod.natCast_eq_natCast_iff]; exact Nat.ModEq.comm
  constructor
  · refine sum_nonneg fun m _ => ?_
    by_cases h : m ≡ a [MOD q] <;> by_cases hp : m.Prime <;>
      simp [h, hp, hm, ArithmeticFunction.vonMangoldt_apply_prime, ArithmeticFunction.vonMangoldt_nonneg]
  · refine sum_le_sum fun m _ => ?_
    by_cases h : m ≡ a [MOD q] <;> by_cases hp : m.Prime <;>
      simp [h, hp, hm, ArithmeticFunction.vonMangoldt_apply_prime, ArithmeticFunction.vonMangoldt_nonneg]

theorem psi_sub_theta_le (n : ℕ) : ψ n - θ n ≤ 2 * √n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Chebyshev.psi_zero, Chebyshev.theta_zero]
  have := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hn : (1:ℝ) ≤ n)
  exact (le_abs_self _).trans this

theorem exp_sqrt_le {c : ℝ} (hc : 0 < c) (E : ℕ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-(c * √(Real.log x))) ≤ 1 / Real.log x ^ E := by
  filter_upwards [Young.Analytic.exp_le_inv_log_pow hc E,
    tendsto_log_atTop.eventually_ge_atTop 1] with x h L1
  refine le_trans ?_ h
  apply Real.exp_le_exp.mpr
  have : Real.log x ^ ((1:ℝ)/10) ≤ √(Real.log x) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le L1 (by norm_num)
  nlinarith

theorem log_sq_small (E : ℕ) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ 2 ≤ x / Real.log x ^ E := by
  have o := (isLittleO_pow_log_id_atTop (n := E+2)).bound
    (show (0:ℝ) < 1 / (|K| + 1) by positivity)
  filter_upwards [o, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with x hx L1 x1
  simp only [id, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.log x ^ (E+2)),
    abs_of_nonneg (by linarith : (0:ℝ) ≤ x)] at hx
  have LE : 0 < Real.log x ^ E := by positivity
  rw [le_div_iff₀ LE, mul_assoc, ← pow_add, add_comm]
  have k : K ≤ |K| + 1 := by linarith [le_abs_self K]
  have : Real.log x ^ (E+2) * (|K| + 1) ≤ x := by
    calc Real.log x ^ (E+2) * (|K| + 1) ≤ 1 / (|K| + 1) * x * (|K| + 1) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = x := by field_simp
  have := mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ Real.log x ^ (E+2))
  nlinarith

theorem log_pow_mul_le_sqrt (k : ℕ) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ k ≤ √x := by
  have ε : (0:ℝ) < 1 / (2 ^ k * (|K| + 1)) := by positivity
  have o := (isLittleO_pow_log_id_atTop (n := k)).bound ε
  filter_upwards [tendsto_sqrt_atTop.eventually o, eventually_ge_atTop 1] with x hx x1
  have L0 : 0 ≤ Real.log x := Real.log_nonneg x1
  have s0 : 0 ≤ √x := Real.sqrt_nonneg x
  simp only [id, Real.norm_eq_abs, Real.log_sqrt (by linarith : (0:ℝ) ≤ x)] at hx
  rw [abs_of_nonneg (by positivity), abs_of_nonneg s0, div_pow] at hx
  have h1 : Real.log x ^ k ≤ √x / (|K| + 1) := by
    have h2 : (0:ℝ) < 2 ^ k := by positivity
    rw [div_le_iff₀ h2] at hx
    calc Real.log x ^ k ≤ 1 / (2 ^ k * (|K| + 1)) * √x * 2 ^ k := hx
      _ = √x / (|K| + 1) := by field_simp
  have h3 : K * Real.log x ^ k ≤ (|K| + 1) * Real.log x ^ k :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)
  have h4 : (|K| + 1) * Real.log x ^ k ≤ (|K| + 1) * (√x / (|K| + 1)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : (|K| + 1) * (√x / (|K| + 1)) = √x := by field_simp
  linarith

/-- Log-power Siegel-Walfisz for `θ` in progressions. -/
theorem thetaAP_SW (A E : ℕ) : ∃ C : ℝ, ∃ N0 : ℕ, 0 ≤ C ∧ ∀ n : ℕ, N0 ≤ n →
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log n ^ A → ∀ a : ℕ, a.Coprime q →
      |Stage2DirichletAP.chebyshevThetaAP q a n - n / q.totient| ≤ C * n / Real.log n ^ E := by
  obtain ⟨c, hc, sw⟩ := Young.Analytic.siegelWalfiszAP
  obtain ⟨C1, hC1, sw⟩ := sw ((A:ℝ) + 1) (by positivity)
  obtain ⟨E1, E10, hE1⟩ := Young.Analytic.thetaPNT_all E
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((exp_sqrt_le hc E).and ((Young.Analytic.sqrt_log_small E).and
      ((log_sq_small E ((A:ℝ) / Real.log 2)).and
        ((tendsto_log_atTop.eventually_ge_atTop 1).and (eventually_ge_atTop 2)))))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ev
  refine ⟨C1 + E1 + 3, N0, by positivity, fun n hn q hq hqn a cop => ?_⟩
  obtain ⟨ex, sq, ls, L1, n2⟩ := hN0 n hn
  set x : ℝ := (n : ℝ) with hx
  have n2' : 2 ≤ n := by have := n2; rw [hx] at this; exact_mod_cast this
  have LE : 0 < Real.log x ^ E := by positivity
  have tq : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have tq0 : (0:ℝ) < q.totient := by linarith
  have : NeZero q := ⟨by omega⟩
  -- the `ψ` Siegel-Walfisz bound
  have qA : (q : ℝ) ≤ Real.log x ^ ((A:ℝ) + 1) := by
    rw [Real.rpow_add_one (by linarith), Real.rpow_natCast]
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ Real.log x) A]
  have s := sw (ZMod.unitOfCoprime a cop) n2' qA
  rw [ZMod.coe_unitOfCoprime] at s
  have lq : Real.log q ≤ A * Real.log x := by
    have h1 := Real.log_le_log (by exact_mod_cast hq) hqn
    rw [Real.log_pow] at h1
    have h2 : Real.log (Real.log x) ≤ Real.log x := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x); linarith
    calc Real.log q ≤ A * Real.log (Real.log x) := h1
      _ ≤ A * Real.log x := mul_le_mul_of_nonneg_left h2 (by positivity)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have t3 : Real.log q * Real.log x / Real.log 2 ≤ x / Real.log x ^ E := by
    refine le_trans ?_ ls
    rw [div_le_iff₀ l2]
    have : (A:ℝ) / Real.log 2 * Real.log x ^ 2 * Real.log 2 = A * Real.log x * Real.log x := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right lq (by linarith)
  have t1 : C1 * (x * Real.exp (-(c * √(Real.log x)))) ≤ C1 * (x / Real.log x ^ E) := by
    apply mul_le_mul_of_nonneg_left _ hC1.le
    calc x * Real.exp (-(c * √(Real.log x))) ≤ x * (1 / Real.log x ^ E) :=
          mul_le_mul_of_nonneg_left ex (by linarith)
      _ = _ := by ring
  -- `ψ(n) - n`
  have th := hE1 x (by linarith)
  have pt := psi_sub_theta_le n
  have p0 : 0 ≤ ψ x - θ x := by
    have := Chebyshev.theta_le_psi x; linarith
  have psiB : |ψ x - x| ≤ E1 * x / Real.log x ^ E + x / Real.log x ^ E := by
    have : |ψ x - x| ≤ |θ x - x| + (ψ x - θ x) := by
      rw [abs_le]; constructor <;> [linarith [neg_abs_le (θ x - x)]; linarith [le_abs_self (θ x - x)]]
    linarith
  obtain ⟨d0, d1⟩ := psiAP_sub_thetaAP n q a
  rw [psi_eq] at s
  set P := Young.Analytic.psiAP n q (a : ZMod q)
  set T := Stage2DirichletAP.chebyshevThetaAP q a n
  have e : T - x / q.totient = (P - ψ x / q.totient) + (ψ x - x) / q.totient - (P - T) := by
    field_simp; ring
  rw [e]
  have h2 : |(ψ x - x) / q.totient| ≤ |ψ x - x| := by
    rw [abs_div, abs_of_pos tq0]; exact div_le_self (abs_nonneg _) tq
  have h3 : |P - T| ≤ x / Real.log x ^ E := by
    rw [abs_of_nonneg d0]; linarith
  calc _ ≤ |P - ψ x / q.totient| + |(ψ x - x) / q.totient| + |P - T| := by
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C1 * (x / Real.log x ^ E) + x / Real.log x ^ E +
          (E1 * x / Real.log x ^ E + x / Real.log x ^ E) + x / Real.log x ^ E := by
        gcongr
        · linarith
        · linarith
    _ = (C1 + E1 + 3) * x / Real.log x ^ E := by ring

end Young.Circle
