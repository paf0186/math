import ButsonTowers.ShortIntervalLogGrowth

namespace Young
open Filter

theorem bitScale_tendsto :
    Filter.Tendsto (fun x : ℕ => Nat.sqrt (Nat.log 2 x)) Filter.atTop Filter.atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^(b*b))] with x hx
  rw [Nat.le_sqrt]
  exact Nat.le_log_of_pow_le (by norm_num) hx

theorem bitScale (C : ℕ) : ∀ᶠ x : ℕ in Filter.atTop,
    let s := Nat.sqrt (Nat.log 2 x)
    let k := C*3^ButsonTowers.ShortIntervalBound.logStar (x:ℝ)
    2^(s^2) ≤ x ∧ x < 2^((s+1)^2) ∧ 2^k ≤ s ∧
    ∀ p : ℕ, Real.exp (10*Real.sqrt (Real.log x)) ≤ p →
      (p:ℝ) ≤ Real.rpow x (1/10:ℝ) → 2^(4*s) ≤ p ∧ p^10 ≤ x := by
  have hg := tendsto_natCast_atTop_atTop.eventually
    (ButsonTowers.ShortIntervalBound.eventually_gap_pow_le_iterated_log C 2 1)
  filter_upwards [hg, eventually_ge_atTop 1] with x hgap hx1
  intro s k
  set n := Nat.log 2 x with hn
  have hlo : 2^n ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hhi : x < 2^(n+1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hs1 : s^2 ≤ n := Nat.sqrt_le' n
  have hs2 : n < (s+1)^2 := Nat.lt_succ_sqrt' n
  have hxpos : (0:ℝ) < x := by exact_mod_cast hx1
  refine ⟨le_trans (Nat.pow_le_pow_right (by norm_num) hs1) hlo,
    lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega)), ?_, ?_⟩
  · simp only [Function.iterate_one] at hgap
    have hlt : Real.logb 2 x < (n+1 : ℕ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hxpos, Real.rpow_natCast]
      exact_mod_cast hhi
    have h1 : ((2:ℕ)^k)^2 < (s+1)^2 := by
      have : (((2:ℕ)^k)^2 : ℝ) < (n+1 : ℕ) := by
        push_cast at hlt ⊢; exact lt_of_le_of_lt hgap hlt
      have : ((2:ℕ)^k)^2 < n+1 := by exact_mod_cast this
      omega
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2:ℕ) ≠ 0)).1 h1
    omega
  · intro p hp1 hp2
    have hp0 : (0:ℝ) ≤ p := by positivity
    constructor
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2' : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num); linarith
      have hnx : (n:ℝ) * Real.log 2 ≤ Real.log x := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hlo)
      have hsn : ((s:ℝ))^2 ≤ n := by exact_mod_cast hs1
      have key : 4 * (s:ℝ) * Real.log 2 ≤ 10 * Real.sqrt (Real.log x) := by
        have h0 : 0 ≤ Real.log x := le_trans (by positivity) hnx
        rw [show 10 * Real.sqrt (Real.log x) = Real.sqrt (100 * Real.log x) by
          rw [Real.sqrt_mul (by norm_num), show (100:ℝ) = 10^2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        apply Real.le_sqrt_of_sq_le
        have : (4 * (s:ℝ) * Real.log 2)^2 = 16 * (s:ℝ)^2 * (Real.log 2 * Real.log 2) := by
          ring
        rw [this]
        have hll : Real.log 2 * Real.log 2 ≤ Real.log 2 := by nlinarith
        have : 16 * (s:ℝ)^2 * (Real.log 2 * Real.log 2) ≤ 16 * n * Real.log 2 := by
          have := mul_le_mul hsn hll (by positivity) (by positivity)
          nlinarith
        nlinarith
      have : ((2^(4*s) : ℕ) : ℝ) ≤ p := by
        refine le_trans ?_ hp1
        rw [show ((2^(4*s) : ℕ) : ℝ) = Real.exp (4 * (s:ℝ) * Real.log 2) by
          rw [show 4 * (s:ℝ) * Real.log 2 = ((4*s : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
          push_cast; rfl]
        exact Real.exp_le_exp.2 key
      exact_mod_cast this
    · have : (p:ℝ)^10 ≤ x := by
        calc (p:ℝ)^10 ≤ (Real.rpow x (1/10:ℝ))^10 := pow_le_pow_left₀ hp0 hp2 10
          _ = x := by
            rw [Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
            norm_num
      exact_mod_cast this

end Young
