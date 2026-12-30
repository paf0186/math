/- Source: claude-review-primes, Young/PrimesAsymp.lean. -/
import WithBV.PrimesInputs

/-!
# Growth facts used to choose the parameters in `PrimesAssembly`
-/

open Filter Real
namespace Young.PrimesReview

theorem poly_le_exp (k : ℕ) (a : ℝ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ m : ℕ in atTop, a * (m:ℝ)^k ≤ r^m := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt k hr
  have ev := t.eventually (gt_mem_nhds (show (0:ℝ) < 1/(|a|+1) by positivity))
  filter_upwards [ev] with m hm
  have rp : 0 < r^m := pow_pos (by linarith) m
  rw [div_lt_iff₀ rp] at hm
  have mk : 0 ≤ (m:ℝ)^k := by positivity
  calc a * (m:ℝ)^k ≤ |a| * (m:ℝ)^k := by gcongr; exact le_abs_self a
    _ ≤ (|a|+1) * (1/(|a|+1) * r^m) := by gcongr; linarith
    _ = r^m := by field_simp

theorem log_pow_le_rpow (a : ℕ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, c * Real.log t ^ a ≤ t ^ b := by
  have o := (isLittleO_log_rpow_rpow_atTop (a:ℝ) hb).bound
    (show (0:ℝ) < 1/(|c|+1) by positivity)
  filter_upwards [o, eventually_ge_atTop 1] with t ht t1
  have l0 : 0 ≤ Real.log t := Real.log_nonneg t1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at ht
  calc c * Real.log t ^ a ≤ |c| * Real.log t ^ a := by gcongr; exact le_abs_self c
    _ ≤ (|c|+1) * (1/(|c|+1) * t^b) := by gcongr; linarith
    _ = t^b := by field_simp

/-- The master inequality for the auxiliary range: with
`G = (log₂(10t+13))^(8T)`, eventually
`G (3(10t+11)^0.9 + D G + D' + 2 log₂(c₅(t+1)²+1) + 1) ≤ t`. -/
theorem master (T : ℕ) {D D' c₅ : ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D') (hc : 0 ≤ c₅) :
    ∀ᶠ t : ℝ in atTop,
      (Real.logb 2 (10*t+13))^(8*T) * (3*(10*t+11)^(9/10:ℝ) +
        D * (Real.logb 2 (10*t+13))^(8*T) + D' +
        2 * Real.logb 2 (c₅*(t+1)^2+1) + 1) ≤ t := by
  set c9 : ℝ := 63 + D + D' + 2
  filter_upwards [log_pow_le_rpow (8*T) (4^(8*T)) (show (0:ℝ) < 1/20 by norm_num),
    log_pow_le_rpow 1 12 (show (0:ℝ) < 1/20 by norm_num),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)).eventually_ge_atTop c9,
    eventually_ge_atTop (23:ℝ), eventually_ge_atTop (4*(c₅+1))]
    with t h1 h2 h3 t23 tc
  have t1 : (1:ℝ) ≤ t := by linarith
  have t0 : (0:ℝ) < t := by linarith
  set l := Real.log t
  have l0 : 0 ≤ l := Real.log_nonneg t1
  have l23 : Real.log 23 ≤ l := Real.log_le_log (by norm_num) t23
  have l2 : (1/2:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have l2p : 0 < Real.log 2 := by linarith
  -- logb bounds
  have g1 : Real.logb 2 (10*t+13) ≤ 4*l := by
    have a : Real.log (10*t+13) ≤ Real.log (23*t) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) t0.ne'] at a
    have : Real.log (10*t+13) ≤ 2*l := by linarith
    have p : 0 ≤ Real.log (10*t+13) := Real.log_nonneg (by linarith)
    unfold Real.logb
    rw [div_le_iff₀ l2p]; nlinarith
  have g0 : 0 ≤ Real.logb 2 (10*t+13) := Real.logb_nonneg (by norm_num) (by linarith)
  have G1 : (Real.logb 2 (10*t+13))^(8*T) ≤ t^(1/20:ℝ) := by
    calc (Real.logb 2 (10*t+13))^(8*T) ≤ (4*l)^(8*T) := pow_le_pow_left₀ g0 g1 _
      _ = 4^(8*T) * l^(8*T) := by rw [mul_pow]
      _ ≤ _ := h1
  have q1 : Real.logb 2 (c₅*(t+1)^2+1) ≤ 6*l := by
    have a : c₅*(t+1)^2+1 ≤ t^3 := by
      have : (t+1)^2 ≤ 4*t^2 := by nlinarith
      have : c₅*(t+1)^2 + 1 ≤ (c₅+1)*(4*t^2) := by nlinarith
      nlinarith
    have b := Real.log_le_log (by positivity) a
    rw [Real.log_pow] at b
    have p : 0 ≤ Real.log (c₅*(t+1)^2+1) := Real.log_nonneg (by nlinarith)
    unfold Real.logb
    rw [div_le_iff₀ l2p]; push_cast at b; nlinarith
  have q0 : 0 ≤ Real.logb 2 (c₅*(t+1)^2+1) := Real.logb_nonneg (by norm_num) (by nlinarith)
  have r9 : (10*t+11)^(9/10:ℝ) ≤ 21 * t^(9/10:ℝ) := by
    calc (10*t+11)^(9/10:ℝ) ≤ (21*t)^(9/10:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 21^(9/10:ℝ) * t^(9/10:ℝ) := Real.mul_rpow (by norm_num) t0.le
      _ ≤ 21 * t^(9/10:ℝ) := by
          gcongr
          calc (21:ℝ)^(9/10:ℝ) ≤ 21^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 21 := Real.rpow_one 21
  have s20 : t^(1/20:ℝ) ≤ t^(9/10:ℝ) := Real.rpow_le_rpow_of_exponent_le t1 (by norm_num)
  have one9 : (1:ℝ) ≤ t^(9/10:ℝ) := Real.one_le_rpow t1 (by norm_num)
  have l12 : 12 * l ≤ t^(1/20:ℝ) := by simpa using h2
  have br : 3*(10*t+11)^(9/10:ℝ) + D * (Real.logb 2 (10*t+13))^(8*T) + D' +
      2 * Real.logb 2 (c₅*(t+1)^2+1) + 1 ≤ c9 * t^(9/10:ℝ) := by
    simp only [c9]
    nlinarith [mul_le_mul_of_nonneg_left (G1.trans s20) hD, mul_le_mul_of_nonneg_left one9 hD']
  have Gp : 0 ≤ (Real.logb 2 (10*t+13))^(8*T) := pow_nonneg g0 _
  calc _ ≤ t^(1/20:ℝ) * (c9 * t^(9/10:ℝ)) := mul_le_mul G1 br (by positivity) (by positivity)
    _ ≤ t^(1/20:ℝ) * (t^(1/20:ℝ) * t^(9/10:ℝ)) := by gcongr
    _ = t := by
        rw [← Real.rpow_add t0, ← Real.rpow_add t0]; norm_num

/-- `Li(x) ≥ 0` for `x ≥ 2`. -/
theorem Li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ Li x := by
  unfold Li
  apply intervalIntegral.integral_nonneg hx
  intro t ht
  have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  positivity

/-- `Li(x) ≤ 3x/log x` for large `x`. -/
theorem Li_le : ∀ᶠ x : ℝ in atTop, Li x ≤ 3 * (x / Real.log x) := by
  have o := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1/2 by norm_num)).bound
    (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [o, eventually_ge_atTop (16:ℝ)] with x hx x16
  have x0 : 0 < x := by linarith
  have s4 : 4 ≤ √x := by
    rw [show (4:ℝ) = √16 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt x16
  have sx : √x ≤ x := by
    have := Real.sqrt_le_sqrt (show x ≤ x^2 by nlinarith)
    rwa [Real.sqrt_sq x0.le] at this
  have lx : 0 < Real.log x := Real.log_pos (by linarith)
  have ls : Real.log √x = Real.log x / 2 := by
    rw [Real.log_sqrt x0.le]
  have cont : ∀ a b : ℝ, 2 ≤ a → a ≤ b → ContinuousOn (fun t => 1 / Real.log t) (Set.uIcc a b) := by
    intro a b ha hab
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (Real.continuousOn_log.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
      fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
  have i1 := (cont 2 √x (by linarith) (by linarith)).intervalIntegrable (μ := MeasureTheory.volume)
  have i2 := (cont √x x (by linarith) sx).intervalIntegrable (μ := MeasureTheory.volume)
  unfold Li
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have l2 : (1/2:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have b1 : ∫ t in (2:ℝ)..√x, 1 / Real.log t ≤ ∫ t in (2:ℝ)..√x, (2:ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) i1 intervalIntegrable_const (fun t ht => by
      have : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      rw [div_le_iff₀ (by linarith)]; linarith)
  have b2 : ∫ t in √x..x, 1 / Real.log t ≤ ∫ t in √x..x, 2 / Real.log x :=
    intervalIntegral.integral_mono_on sx i2 intervalIntegrable_const (fun t ht => by
      have : Real.log √x ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      rw [ls] at this
      have lt : 0 < Real.log t := by linarith
      rw [div_le_div_iff₀ lt lx]; linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul] at b1 b2
  rw [Real.rpow_one, Real.norm_of_nonneg lx.le, Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hx
  have key : 2 * (√x - 2) ≤ x / Real.log x := by
    rw [le_div_iff₀ lx]
    have := Real.mul_self_sqrt x0.le
    nlinarith [Real.sqrt_nonneg x]
  have k2 : (x - √x) * (2 / Real.log x) ≤ 2 * (x / Real.log x) := by
    rw [mul_div_assoc']
    rw [show 2 * (x / Real.log x) = 2 * x / Real.log x by ring]
    apply div_le_div_of_nonneg_right _ lx.le
    nlinarith [Real.sqrt_nonneg x]
  linarith

end Young.PrimesReview
