/- Source: claude-review-base, Young/WS/Lemma52Num.lean. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Numeric finish for Lemma 5.2: the four terms of `weighted_sum` are at most
`A Y / (m L^j) W Gm^(3+kw)` once `L^2 ≤ Y^0.15`. -/

namespace Young.Sieve

theorem finish52 {Y L Ln m R E Dq Q Cw q W Gm C : ℝ} {j kw : ℕ}
    (hY : 1 ≤ Y) (hL : 1 ≤ L) (hpoly : L ^ 2 ≤ Y ^ (0.15:ℝ))
    (hm1 : 1 ≤ m) (hmY : m ≤ Y ^ (0.2:ℝ)) (hC : 0 < C)
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * C * Y) (hE : Y ^ (0.4:ℝ) / 2 ≤ E) (hEu : E ≤ Y ^ (0.4:ℝ)) (hE0 : 0 < E)
    (hDq0 : 0 ≤ Dq) (hDq : Dq ≤ (2 * C + 1) * Y ^ (0.25:ℝ))
    (hLn : L / 200 ≤ Ln) (hj1 : 1 ≤ j) (hj2 : j ≤ 2)
    (hCw : 0 ≤ Cw) (hq : 0 ≤ q) (hW : 1 ≤ W) (hGm : 1 ≤ Gm)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ q * W * Gm ^ 3 / Ln ^ j) :
    1 + Cw * Q * (R / m * Gm ^ kw + E) + Cw * (R / m + 1) * Dq / E ≤
      (1 + Cw * q * 40000 * (2 * C + 2) + 4 * Cw * (2 * C + 1) ^ 2) *
        (Y / (m * L ^ j)) * W * Gm ^ (3 + kw) := by
  have Y0 : 0 < Y := by linarith
  have m0 : 0 < m := by linarith
  have L0 : 0 < L := by linarith
  have Ln0 : 0 < Ln := by linarith [div_pos L0 (by norm_num : (0:ℝ) < 200)]
  -- Y / m ≥ Y^0.8
  have Y02 : Y ^ (0.2:ℝ) * Y ^ (0.8:ℝ) = Y := by
    rw [← Real.rpow_add Y0]; norm_num
  have ym : Y ^ (0.8:ℝ) ≤ Y / m := by
    rw [le_div_iff₀ m0]
    calc Y ^ (0.8:ℝ) * m ≤ Y ^ (0.8:ℝ) * Y ^ (0.2:ℝ) := by gcongr
      _ = Y := by linarith [Y02]
  have p15 : Y ^ (0.15:ℝ) ≤ Y ^ (0.8:ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have p40 : Y ^ (0.4:ℝ) ≤ Y ^ (0.8:ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  set y := Y / (m * L ^ j) with hy
  have Lj1 : 1 ≤ L ^ j := one_le_pow₀ hL
  have Ljle : L ^ j ≤ L ^ 2 := pow_le_pow_right₀ hL hj2
  have Lj0 : 0 < L ^ j := by positivity
  have hy' : y * L ^ j = Y / m := by rw [hy]; field_simp
  -- y ≥ 1
  have y1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    have a1 : L ^ j ≤ Y ^ (0.8:ℝ) := by linarith
    have a2 : m * L ^ j ≤ m * Y ^ (0.8:ℝ) := mul_le_mul_of_nonneg_left a1 m0.le
    have a3 : Y ^ (0.8:ℝ) * m ≤ Y := (le_div_iff₀ m0).mp ym
    linarith
  -- 1/Ln^j ≤ 40000 / L^j
  have lnj : 1 / Ln ^ j ≤ 40000 / L ^ j := by
    rw [div_le_div_iff₀ (by positivity) Lj0]
    have h200 : (L / 200) ^ j ≤ Ln ^ j := pow_le_pow_left₀ (by positivity) hLn j
    have e : (L / 200) ^ j = L ^ j / 200 ^ j := div_pow _ _ _
    have p : (200:ℝ) ^ j ≤ 40000 := by
      calc (200:ℝ) ^ j ≤ 200 ^ 2 := pow_le_pow_right₀ (by norm_num) hj2
        _ = 40000 := by norm_num
    rw [e, div_le_iff₀ (by positivity)] at h200
    have Lnj : 0 ≤ Ln ^ j := by positivity
    calc 1 * L ^ j = L ^ j := one_mul _
      _ ≤ Ln ^ j * 200 ^ j := h200
      _ ≤ Ln ^ j * 40000 := mul_le_mul_of_nonneg_left p Lnj
      _ = 40000 * Ln ^ j := by ring
  have Qb : Q ≤ q * W * Gm ^ 3 * (40000 / L ^ j) := by
    calc Q ≤ q * W * Gm ^ 3 / Ln ^ j := hQ
      _ = q * W * Gm ^ 3 * (1 / Ln ^ j) := by ring
      _ ≤ _ := by gcongr
  have Gk : Gm ^ kw * Gm ^ 3 = Gm ^ (3 + kw) := by rw [← pow_add, add_comm]
  have G3 : Gm ^ 3 ≤ Gm ^ (3 + kw) := pow_le_pow_right₀ hGm (by omega)
  have Gk1 : 1 ≤ Gm ^ (3 + kw) := one_le_pow₀ hGm
  have WG : 1 ≤ W * Gm ^ (3 + kw) := one_le_mul_of_one_le_of_one_le hW Gk1
  set P := W * Gm ^ (3 + kw)
  -- term 2: Cw Q (R/m) Gm^kw
  have RM : R / m ≤ (2 * C) * (Y / m) := by
    rw [show (2 * C) * (Y / m) = (2 * C * Y) / m by ring]; gcongr
  have t2 : Cw * Q * (R / m * Gm ^ kw) ≤ Cw * q * 40000 * (2 * C) * y * P := by
    have h1 : Q * (R / m * Gm ^ kw) ≤ q * W * Gm ^ 3 * (40000 / L ^ j) * ((2 * C) * (Y / m) * Gm ^ kw) := by
      gcongr
    have h2 : q * W * Gm ^ 3 * (40000 / L ^ j) * ((2 * C) * (Y / m) * Gm ^ kw)
        = q * 40000 * (2 * C) * (y * L ^ j / L ^ j) * (W * (Gm ^ kw * Gm ^ 3)) := by
      rw [hy']; field_simp; try ring
    rw [h2, Gk, mul_div_assoc, div_self Lj0.ne', mul_one] at h1
    calc Cw * Q * (R / m * Gm ^ kw) = Cw * (Q * (R / m * Gm ^ kw)) := by ring
      _ ≤ Cw * (q * 40000 * (2 * C) * y * P) := by gcongr
      _ = _ := by ring
  -- term 3: Cw Q E
  have t3 : Cw * Q * E ≤ Cw * q * 40000 * y * P := by
    have h1 : Q * E ≤ q * W * Gm ^ 3 * (40000 / L ^ j) * (Y / m) := by
      have : E ≤ Y / m := hEu.trans (p40.trans ym)
      gcongr
    have h2 : q * W * Gm ^ 3 * (40000 / L ^ j) * (Y / m) = q * 40000 * (W * Gm ^ 3) * y := by
      rw [← hy']; field_simp
    have h3 : W * Gm ^ 3 ≤ P := mul_le_mul_of_nonneg_left G3 (by linarith)
    calc Cw * Q * E = Cw * (Q * E) := by ring
      _ ≤ Cw * (q * 40000 * (W * Gm ^ 3) * y) := by rw [← h2]; gcongr
      _ ≤ Cw * (q * 40000 * P * y) := by
          have u1 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ q * 40000)
          have u2 := mul_le_mul_of_nonneg_right u1 (by linarith : (0:ℝ) ≤ y)
          have u3 : q * 40000 * (W * Gm ^ 3) * y ≤ q * 40000 * P * y := by linarith
          exact mul_le_mul_of_nonneg_left u3 hCw
      _ = _ := by ring
  -- term 4: the tail
  have t4 : Cw * (R / m + 1) * Dq / E ≤ 2 * Cw * (2 * C + 1) ^ 2 * y := by
    have ym1 : 1 ≤ Y / m := le_trans (Real.one_le_rpow hY (by norm_num)) ym
    have RM1 : R / m + 1 ≤ (2 * C + 1) * (Y / m) := by nlinarith
    have q25 : Y ^ (0.25:ℝ) * L ^ 2 ≤ Y ^ (0.4:ℝ) := by
      calc Y ^ (0.25:ℝ) * L ^ 2 ≤ Y ^ (0.25:ℝ) * Y ^ (0.15:ℝ) := by gcongr
        _ = Y ^ (0.4:ℝ) := by rw [← Real.rpow_add Y0]; norm_num
    have DE : Dq / E ≤ 2 * (2 * C + 1) / L ^ 2 := by
      rw [div_le_div_iff₀ hE0 (by positivity)]
      have Y25 : 0 ≤ Y ^ (0.25:ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hDq (sq_nonneg L)]
    have L2j : 2 * (2 * C + 1) / L ^ 2 ≤ 2 * (2 * C + 1) / L ^ j := by gcongr
    calc Cw * (R / m + 1) * Dq / E = Cw * (R / m + 1) * (Dq / E) := by ring
      _ ≤ Cw * ((2 * C + 1) * (Y / m)) * (2 * (2 * C + 1) / L ^ j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left RM1 hCw) (DE.trans L2j)
            (div_nonneg hDq0 hE0.le) (by positivity)
      _ = 2 * Cw * (2 * C + 1) ^ 2 * (Y / m / L ^ j) := by ring
      _ = 2 * Cw * (2 * C + 1) ^ 2 * y := by rw [hy]; field_simp
  have yP : y ≤ y * P := le_mul_of_one_le_right (by linarith) WG
  have P1 : (0:ℝ) ≤ y * P := by positivity
  calc 1 + Cw * Q * (R / m * Gm ^ kw + E) + Cw * (R / m + 1) * Dq / E
      = 1 + Cw * Q * (R / m * Gm ^ kw) + Cw * Q * E + Cw * (R / m + 1) * Dq / E := by ring
    _ ≤ y * P + Cw * q * 40000 * (2 * C) * y * P + Cw * q * 40000 * y * P +
          2 * Cw * (2 * C + 1) ^ 2 * (y * P) := by
        have : 2 * Cw * (2 * C + 1) ^ 2 * y ≤ 2 * Cw * (2 * C + 1) ^ 2 * (y * P) := by gcongr
        linarith
    _ ≤ (1 + Cw * q * 40000 * (2 * C + 2) + 4 * Cw * (2 * C + 1) ^ 2) * (y * P) := by
        have h0 : 0 ≤ Cw * q * 40000 * (y * P) := by positivity
        have h1 : 0 ≤ Cw * (2 * C + 1) ^ 2 * (y * P) := by positivity
        have e : (1 + Cw * q * 40000 * (2 * C + 2) + 4 * Cw * (2 * C + 1) ^ 2) * (y * P) -
            (y * P + Cw * q * 40000 * (2 * C) * y * P + Cw * q * 40000 * y * P +
              2 * Cw * (2 * C + 1) ^ 2 * (y * P)) =
            Cw * q * 40000 * (y * P) + 2 * (Cw * (2 * C + 1) ^ 2 * (y * P)) := by ring
        linarith
    _ = _ := by rw [hy]; ring

end Young.Sieve

namespace Young.Sieve
open Filter Real

theorem log_sq_le_rpow : ∀ᶠ Y : ℝ in atTop, Real.log Y ^ 2 ≤ Y ^ (0.15:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.075)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with Y hY h1
  have l0 : 0 ≤ Real.log Y := Real.log_nonneg h1
  have p0 : 0 ≤ Y ^ (0.075:ℝ) := by positivity
  rw [Real.norm_of_nonneg l0, Real.norm_of_nonneg p0, one_mul] at hY
  calc Real.log Y ^ 2 ≤ (Y ^ (0.075:ℝ)) ^ 2 := pow_le_pow_left₀ l0 hY 2
    _ = Y ^ (0.15:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num

theorem rpow_ge (r c : ℝ) (hr : 0 < r) : ∀ᶠ Y : ℝ in atTop, c ≤ Y ^ r :=
  (tendsto_rpow_atTop hr).eventually_ge_atTop c

/-- The numeric facts used for Lemma 5.2 at a large real `Y`. -/
theorem ev52 (C c0 : ℝ) (hC : 0 < C) (hc0 : 0 < c0) : ∀ᶠ Y : ℝ in atTop,
    1 ≤ Y ∧ 1 ≤ Real.log Y ∧ Real.log Y ^ 2 ≤ Y ^ (0.15:ℝ) ∧
    5 ≤ ⌊Y ^ (1/100:ℝ)⌋₊ ∧ ((⌊Y ^ (1/100:ℝ)⌋₊ : ℕ) : ℝ) < c0 * Y ∧
    Real.log Y / 200 ≤ Real.log (⌊Y ^ (1/100:ℝ)⌋₊) ∧
    0 < ⌊Y ^ (0.4:ℝ)⌋₊ ∧ Y ^ (0.4:ℝ) / 2 ≤ ⌊Y ^ (0.4:ℝ)⌋₊ ∧ ((⌊Y ^ (0.4:ℝ)⌋₊ : ℕ) : ℝ) ≤ Y ^ (0.4:ℝ) ∧
    (∀ m : ℕ, (m:ℝ) ≤ Y ^ (0.2:ℝ) →
      (⌊Y ^ (1/100:ℝ)⌋₊) ^ 32 * (m * ⌊Y ^ (0.4:ℝ)⌋₊) ≤ 2 * ⌊C * Y⌋₊) ∧
    (((2 * ⌊C * Y⌋₊ + 1 : ℕ)) : ℝ) ^ (1/4:ℝ) ≤ (2 * C + 1) * Y ^ (0.25:ℝ) ∧
    ((2 * ⌊C * Y⌋₊ : ℕ) : ℝ) ≤ 2 * C * Y := by
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (200:ℝ),
    log_sq_le_rpow, rpow_ge (1/100) 6 (by norm_num), rpow_ge 0.99 (1/c0 + 1) (by norm_num),
    rpow_ge 0.4 2 (by norm_num), rpow_ge 0.08 (1/C + 1) (by norm_num),
    eventually_ge_atTop (2/C + 1)] with Y h1 hlog hsq hn6 h99 h4 h08 hCY
  have Y0 : 0 < Y := by linarith
  set y := Y ^ (1/100:ℝ) with hy
  set n := ⌊y⌋₊
  have ny : (n:ℝ) ≤ y := Nat.floor_le (by positivity)
  have yn : y < n + 1 := Nat.lt_floor_add_one y
  have n5 : 5 ≤ n := by
    have : (5:ℝ) ≤ n := by linarith
    exact_mod_cast this
  have l2 := Real.log_two_lt_d9
  refine ⟨h1, by linarith, hsq, n5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- n < c0 Y
    have e : y * Y ^ (0.99:ℝ) = Y := by rw [hy, ← Real.rpow_add Y0]; norm_num
    have : 1 < c0 * Y ^ (0.99:ℝ) := by
      have := mul_le_mul_of_nonneg_left h99 hc0.le
      rw [mul_add, mul_one_div_cancel hc0.ne'] at this; linarith
    have yp : 0 < y := by positivity
    nlinarith
  · -- log n ≥ log Y / 200
    have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have half : y / 2 ≤ n := by linarith
    have ly : Real.log y = Real.log Y / 100 := by rw [hy, Real.log_rpow Y0]; ring
    have := Real.log_le_log (by positivity) half
    rw [Real.log_div (by positivity) (by norm_num), ly] at this
    have : Real.log 2 ≤ Real.log Y / 200 := by linarith
    linarith
  · exact Nat.floor_pos.mpr (by linarith)
  · have := Nat.lt_floor_add_one (Y ^ (0.4:ℝ)); linarith
  · exact Nat.floor_le (by positivity)
  · intro m hm
    have Ef : ((⌊Y ^ (0.4:ℝ)⌋₊ : ℕ) : ℝ) ≤ Y ^ (0.4:ℝ) := Nat.floor_le (by positivity)
    have n32 : (n:ℝ) ^ 32 ≤ Y ^ (0.32:ℝ) := by
      calc (n:ℝ) ^ 32 ≤ y ^ 32 := pow_le_pow_left₀ (by positivity) ny 32
        _ = Y ^ (0.32:ℝ) := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul Y0.le]; norm_num
    have prod : (n:ℝ) ^ 32 * (m * ⌊Y ^ (0.4:ℝ)⌋₊) ≤ Y ^ (0.92:ℝ) := by
      calc (n:ℝ) ^ 32 * (m * ⌊Y ^ (0.4:ℝ)⌋₊) ≤ Y ^ (0.32:ℝ) * (Y ^ (0.2:ℝ) * Y ^ (0.4:ℝ)) := by
            gcongr
        _ = Y ^ (0.92:ℝ) := by rw [← Real.rpow_add Y0, ← Real.rpow_add Y0]; norm_num
    have e92 : Y ^ (0.92:ℝ) * Y ^ (0.08:ℝ) = Y := by rw [← Real.rpow_add Y0]; norm_num
    have CY : Y ^ (0.92:ℝ) ≤ C * Y := by
      have : 1 ≤ C * Y ^ (0.08:ℝ) := by
        have := mul_le_mul_of_nonneg_left h08 hC.le
        rw [mul_add, mul_one_div_cancel hC.ne'] at this; linarith
      have p : 0 ≤ Y ^ (0.92:ℝ) := by positivity
      nlinarith
    have fl : C * Y ≤ 2 * ((⌊C * Y⌋₊ : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (C * Y)
      have : 2 ≤ C * Y := by
        have := mul_le_mul_of_nonneg_left hCY hC.le
        rw [mul_add, mul_div_cancel₀ _ hC.ne'] at this; linarith
      linarith
    have : ((n ^ 32 * (m * ⌊Y ^ (0.4:ℝ)⌋₊) : ℕ) : ℝ) ≤ ((2 * ⌊C * Y⌋₊ : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · -- tail
    have fl : ((⌊C * Y⌋₊ : ℕ) : ℝ) ≤ C * Y := Nat.floor_le (by positivity)
    have b : ((2 * ⌊C * Y⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * C + 1) * Y := by push_cast; nlinarith
    calc ((2 * ⌊C * Y⌋₊ + 1 : ℕ) : ℝ) ^ (1/4:ℝ) ≤ ((2 * C + 1) * Y) ^ (1/4:ℝ) :=
          Real.rpow_le_rpow (by positivity) b (by norm_num)
      _ = (2 * C + 1) ^ (1/4:ℝ) * Y ^ (1/4:ℝ) := Real.mul_rpow (by positivity) Y0.le
      _ ≤ (2 * C + 1) * Y ^ (0.25:ℝ) := by
          rw [show (1/4:ℝ) = 0.25 by norm_num]
          gcongr
          calc (2 * C + 1) ^ (0.25:ℝ) ≤ (2 * C + 1) ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = 2 * C + 1 := Real.rpow_one _
  · have fl : ((⌊C * Y⌋₊ : ℕ) : ℝ) ≤ C * Y := Nat.floor_le (by positivity)
    push_cast; linarith

end Young.Sieve
