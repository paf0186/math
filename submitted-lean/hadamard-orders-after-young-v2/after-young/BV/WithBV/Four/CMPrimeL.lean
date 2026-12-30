/- Source: claude-review-four, Young/Review/CMPrimeL.lean. -/
import WithBV.Four.CMPrime
import WithBV.Four.Blocks52

/-!
# The `L` sum of the main term in (eq:class)
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- `(log X)^A <= Y` eventually. -/
theorem ev_logpow_le_Y (A : ℕ) : ∀ᶠ X : ℝ in atTop, log X ^ A ≤ Yof X := by
  have tx : Tendsto (fun X : ℝ => log X ^ (9/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * A)
  have ev1 : ∀ᶠ x : ℝ in atTop, x ^ (2 * A) * exp (-x) < 1 :=
    (tendsto_order.1 h0).2 _ (by norm_num)
  filter_upwards [tx.eventually ev1, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hX hu
  set u := log X
  set x := u ^ (9/10:ℝ)
  have hx : x ^ (2 * A) ≤ exp x := by
    rw [exp_neg] at hX
    have := exp_pos x
    rw [mul_inv_lt_iff₀ this] at hX
    linarith
  have hux : u ^ A ≤ x ^ (2 * A) := by
    rw [show x ^ (2 * A) = u ^ ((9/10:ℝ) * (2 * A : ℕ)) by
      rw [rpow_mul (by linarith)]; norm_cast]
    rw [show u ^ A = u ^ ((A : ℕ) : ℝ) by norm_cast]
    exact rpow_le_rpow_of_exponent_le hu (by push_cast; nlinarith [(A.cast_nonneg : (0:ℝ) ≤ A)])
  have : Yof X = exp x := rfl
  rw [this]; linarith

/-- `((log X)^(9/10))^e >= (log X)^k` when `(9/10) e >= k`. -/
theorem logpow_comp {X : ℝ} (hX : 1 ≤ log X) (e : ℝ) (k : ℕ) (he : (k:ℝ) ≤ 9/10 * e) :
    log X ^ k ≤ (log X ^ (9/10:ℝ)) ^ e := by
  rw [← rpow_mul (by linarith), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hX he

set_option maxHeartbeats 1000000 in
/-- `sum_{L in [7Y, 7.01Y], L - 1 = ρ (N)} λ(L-1)/L`, with `m = L - 1`. -/
theorem SL_asymp (A B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (N : ℕ) [NeZero N], (N:ℝ) ≤ log X ^ B → ∀ ρ : (ZMod N)ˣ,
      |∑ m ∈ Ioc (⌈7 * Yof X⌉₊ - 2) (⌊7.01 * Yof X⌋₊ - 1), δp N ρ m * (1 / ((m:ℝ) + 1)) -
        log (7.01/7) / N.totient| ≤ C / log X ^ A := by
  obtain ⟨Cw, Cw0, ev⟩ := weighted (2 * A) (2 * B + 1) (by positivity)
  obtain ⟨y0, hy0⟩ := eventually_atTop.mp ev
  refine ⟨15 * Cw + 1, by positivity, ?_⟩
  filter_upwards [tendsto_Yof.eventually (eventually_ge_atTop ((y0:ℝ) + 1000)),
    ev_logpow_le_Y A, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hY hYA hX1 N _ hN ρ
  set Y := Yof X
  have Y0 : 0 < Y := by linarith [(y0.cast_nonneg : (0:ℝ) ≤ y0)]
  have Y1000 : 1000 ≤ Y := by linarith [(y0.cast_nonneg : (0:ℝ) ≤ y0)]
  have logY : log Y = log X ^ (9/10:ℝ) := by simp only [Y, Yof]; rw [log_exp]
  set a := ⌈7 * Y⌉₊
  set b := ⌊7.01 * Y⌋₊
  have a1 : 7 * Y ≤ a := Nat.le_ceil _
  have a2 : (a:ℝ) < 7 * Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have b1 : (b:ℝ) ≤ 7.01 * Y := Nat.floor_le (by linarith)
  have b2 : 7.01 * Y < b + 1 := Nat.lt_floor_add_one _
  have a3 : 3 ≤ a := by have : (3:ℝ) ≤ a := by linarith
                        exact_mod_cast this
  have hab : a ≤ b := by have : (a:ℝ) ≤ b := by linarith
                         exact_mod_cast this
  set y := a - 2
  set x := b - 1
  have yr : (y:ℝ) = a - 2 := by simp only [y]; rw [Nat.cast_sub (by omega)]; simp
  have xr : (x:ℝ) = b - 1 := by simp only [x]; rw [Nat.cast_sub (by omega)]; simp
  have hyx : y + 1 ≤ x := by omega
  have hy : y0 ≤ y := by
    have : (y0:ℝ) ≤ y := by rw [yr]; linarith
    exact_mod_cast this
  have ly : log Y ≤ log (y:ℝ) := log_le_log Y0 (by rw [yr]; linarith)
  have lY0 : 0 ≤ log Y := log_nonneg (by linarith)
  have lXp : 0 < log X ^ A := by positivity
  have hN' : (N:ℝ) ≤ log (y:ℝ) ^ (2 * (B:ℝ) + 1) := by
    rw [show (2 * (B:ℝ) + 1) = ((2 * B + 1 : ℕ) : ℝ) by push_cast; ring]
    refine hN.trans ((logpow_comp hX1 ((2 * B + 1 : ℕ) : ℝ) B (by
      push_cast; nlinarith [(B.cast_nonneg : (0:ℝ) ≤ B)])).trans ?_)
    rw [← logY]
    exact rpow_le_rpow lY0 ly (by positivity)
  have lyA : log X ^ A ≤ log (y:ℝ) ^ (2 * A) := by
    refine (logpow_comp hX1 ((2 * A : ℕ) : ℝ) A (by push_cast; nlinarith
      [(A.cast_nonneg : (0:ℝ) ≤ A)])).trans ?_
    rw [← logY, rpow_natCast]
    exact pow_le_pow_left₀ lY0 ly _
  -- the variation of `1/(m+1)`
  have hV : ∑ n ∈ Ico (y+1) x, |1 / (((n+1:ℕ):ℝ) + 1) - 1 / ((n:ℝ) + 1)| ≤ 1 / Y := by
    have each : ∀ n ∈ Ico (y+1) x, |1 / (((n+1:ℕ):ℝ) + 1) - 1 / ((n:ℝ) + 1)| ≤ 1 / (49 * Y^2) := by
      intro n hn
      have n1 : (a:ℝ) - 1 ≤ n := by
        have := (mem_Ico.mp hn).1
        have : (y + 1 : ℝ) ≤ n := by exact_mod_cast this
        rw [yr] at this; linarith
      push_cast
      have p1 : (0:ℝ) < n + 1 := by linarith
      have p2 : (0:ℝ) < n + 1 + 1 := by linarith
      rw [show 1 / ((n:ℝ) + 1 + 1) - 1 / ((n:ℝ) + 1) = -(1 / ((n + 1) * (n + 1 + 1))) by
        field_simp; ring, abs_neg, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    calc _ ≤ ∑ n ∈ Ico (y+1) x, 1 / (49 * Y^2) := sum_le_sum each
      _ = ((x - (y+1) : ℕ) : ℝ) * (1 / (49 * Y^2)) := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      _ ≤ (7.01 * Y) * (1 / (49 * Y^2)) := by
          gcongr
          have : ((x - (y+1) : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.sub_le x (y+1)
          linarith
      _ ≤ 1 / Y := by
          rw [show (7.01 * Y) * (1 / (49 * Y^2)) = (7.01/49) * (1 / Y) by field_simp]
          have : 0 < 1 / Y := by positivity
          nlinarith
  have w := hy0 y hy x hyx N hN' ρ (fun n => 1 / ((n:ℝ) + 1)) (1 / Y) hV
  -- reindex the main sum to `1/L` over `[a, b]`
  have reidx : ∑ m ∈ Ioc y x, 1 / ((m:ℝ) + 1) = ∑ L ∈ Icc a b, 1 / (L:ℝ) := by
    refine sum_nbij' (· + 1) (· - 1) (fun m hm => ?_) (fun L hL => ?_) (fun m _ => ?_)
      (fun L hL => ?_) (fun m _ => ?_)
    · simp only [mem_coe, mem_Ioc, mem_Icc] at hm ⊢; omega
    · simp only [mem_coe, mem_Ioc, mem_Icc] at hL ⊢; omega
    · simp
    · simp only [mem_coe, mem_Icc] at hL; omega
    · push_cast; ring
  have hw := harm_window Y1000
  have φ1 : (1:ℝ) ≤ N.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have φ0 : (0:ℝ) < N.totient := by linarith
  have mainE : |(∑ n ∈ Ioc y x, 1 / ((n:ℝ) + 1)) / N.totient - log (7.01/7) / N.totient| ≤
      1 / log X ^ A := by
    rw [← sub_div, abs_div, abs_of_pos φ0, div_le_iff₀ φ0, reidx]
    calc _ ≤ 1 / Y := hw
      _ ≤ 1 / log X ^ A := one_div_le_one_div_of_le lXp hYA
      _ ≤ 1 / log X ^ A * N.totient := le_mul_of_one_le_right (by positivity) φ1
  have errE : Cw * x / log (y:ℝ) ^ (2 * A) * (|1 / ((x:ℝ) + 1)| + |1 / (((y+1:ℕ):ℝ) + 1)| + 1 / Y) ≤
      14.02 * Cw / log X ^ A := by
    have f1 : |1 / ((x:ℝ) + 1)| + |1 / (((y+1:ℕ):ℝ) + 1)| + 1 / Y ≤ 2 / Y := by
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hx1 : 7 * Y ≤ (x:ℝ) + 1 := by rw [xr]; linarith
      have hy1 : 7 * Y ≤ ((y+1:ℕ):ℝ) + 1 := by push_cast; rw [yr]; linarith
      have g1 := one_div_le_one_div_of_le (by positivity) hx1
      have g2 := one_div_le_one_div_of_le (by positivity) hy1
      have : 1 / (7 * Y) = (1/7) * (1 / Y) := by field_simp
      have : 0 < 1 / Y := by positivity
      have : 2 / Y = 2 * (1 / Y) := by ring
      linarith
    have xb : (x:ℝ) ≤ 7.01 * Y := by rw [xr]; linarith
    have lyp : 0 < log (y:ℝ) ^ (2 * A) := lt_of_lt_of_le lXp lyA
    calc Cw * x / log (y:ℝ) ^ (2 * A) * (|1 / ((x:ℝ) + 1)| + |1 / (((y+1:ℕ):ℝ) + 1)| + 1 / Y)
        ≤ Cw * (7.01 * Y) / log X ^ A * (2 / Y) := by
          gcongr
      _ = 14.02 * Cw / log X ^ A := by field_simp; ring
  have tri := abs_sub_le (∑ m ∈ Ioc y x, δp N ρ m * (1 / ((m:ℝ) + 1)))
    ((∑ n ∈ Ioc y x, 1 / ((n:ℝ) + 1)) / N.totient) (log (7.01/7) / N.totient)
  have e2 : (15 * Cw + 1) / log X ^ A = 15 * Cw / log X ^ A + 1 / log X ^ A := by ring
  have e3 : 14.02 * Cw / log X ^ A ≤ 15 * Cw / log X ^ A := by gcongr; norm_num
  rw [e2]
  have w' : |∑ n ∈ Ioc y x, δp N ρ n * (1 / ((n:ℝ) + 1)) -
      (∑ n ∈ Ioc y x, 1 / ((n:ℝ) + 1)) / N.totient| ≤
      Cw * x / log (y:ℝ) ^ (2 * A) * (|1 / ((x:ℝ) + 1)| + |1 / (((y+1:ℕ):ℝ) + 1)| + 1 / Y) := w
  linarith

end Young.Review
