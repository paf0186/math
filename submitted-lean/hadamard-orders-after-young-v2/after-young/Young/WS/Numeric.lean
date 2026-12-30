/- Source: claude-review-base, Numeric.lean. -/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Eventual inequalities in `s` used to finish Lemma 5.2. -/

open Filter

namespace Young.Sieve

theorem poly_le_two_pow_div (k : ℕ) : ∀ᶠ s : ℕ in atTop, s^k ≤ 2^(s/200) := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  have ev : ∀ᶠ t : ℕ in atTop, (400:ℝ)^k * (t:ℝ)^k ≤ 2^t := by
    have lim : Tendsto (fun t : ℕ => (400:ℝ)^k * ((t:ℝ)^k / 2^t)) atTop (nhds 0) := by
      simpa using t.const_mul ((400:ℝ)^k)
    filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht
    have p : (0:ℝ) < 2^t := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ p] at ht
    linarith
  have div := (Nat.tendsto_div_const_atTop (by norm_num : (200:ℕ) ≠ 0)).eventually
    (ev.and (eventually_ge_atTop 1))
  filter_upwards [div] with s ⟨hs, h1⟩
  have le : s ≤ 400*(s/200) := by omega
  have : ((s^k : ℕ) : ℝ) ≤ ((2^(s/200) : ℕ) : ℝ) := by
    push_cast
    calc (s:ℝ)^k ≤ ((400*(s/200) : ℕ):ℝ)^k := by gcongr
      _ = (400:ℝ)^k * ((s/200 : ℕ):ℝ)^k := by norm_num [mul_pow]
      _ ≤ _ := hs
  exact_mod_cast this

/-- `h s^2 ≤ 2^s` and `2^(s/2) h s^2 ≤ 2^s` once `h^10 < 2^s`. -/
theorem room_h : ∀ᶠ s : ℕ in atTop, ∀ h : ℕ, h^10 < 2^s →
    2^(s/2) * (h * s^2) ≤ 2^s ∧ h * s^2 ≤ 2^s := by
  filter_upwards [poly_le_two_pow_div 20, eventually_ge_atTop 200] with s hs s2 h hh
  have key : (2^(s/2) * (h * s^2))^10 ≤ (2^s)^10 := by
    calc (2^(s/2) * (h * s^2))^10 = 2^(10*(s/2)) * h^10 * s^20 := by ring
      _ ≤ 2^(10*(s/2)) * 2^s * 2^(s/200) := by gcongr
      _ = 2^(10*(s/2) + s + s/200) := by rw [pow_add, pow_add]
      _ ≤ 2^(10*s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^s)^10 := by rw [← pow_mul, mul_comm]
  have a := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) key
  refine ⟨a, le_trans ?_ a⟩
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- Room for the sieve: `n^32 (4 h s) 2^(s/2) ≤ 2^s` with `n = 2^(s/200)`. -/
theorem room_sieve : ∀ᶠ s : ℕ in atTop, ∀ h : ℕ, h^10 < 2^s →
    (2^(s/200))^32 * ((4*h*s) * 2^(s/2)) ≤ 2^s := by
  filter_upwards [poly_le_two_pow_div 10, eventually_ge_atTop 200] with s hs s2 h hh
  have key : ((2^(s/200))^32 * ((4*h*s) * 2^(s/2)))^10 ≤ (2^s)^10 := by
    calc ((2^(s/200))^32 * ((4*h*s) * 2^(s/2)))^10
          = 2^(320*(s/200)) * 2^20 * h^10 * s^10 * 2^(10*(s/2)) := by
            rw [← pow_mul]; ring
      _ ≤ 2^(320*(s/200)) * 2^20 * 2^s * 2^(s/200) * 2^(10*(s/2)) := by
            gcongr
      _ = 2^(320*(s/200) + 20 + s + s/200 + 10*(s/2)) := by simp only [pow_add]
      _ ≤ 2^(10*s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^s)^10 := by rw [← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) key

/-- The tail: `2 (8 * 2^s)^(1/4) s^2 ≤ 2^(s/2)`. -/
theorem room_tail : ∀ᶠ s : ℕ in atTop,
    2 * ((8 * 2^s : ℕ) : ℝ)^(1/4:ℝ) * (s:ℝ)^2 ≤ ((2^(s/2) : ℕ) : ℝ) := by
  filter_upwards [poly_le_two_pow_div 8, eventually_ge_atTop 2000] with s hs s2
  have nat : 2^4 * (8 * 2^s) * s^8 ≤ (2^(s/2))^4 := by
    calc 2^4 * (8 * 2^s) * s^8 ≤ 2^4 * (8 * 2^s) * 2^(s/200) := by gcongr
      _ = 2^(4 + 3 + s + s/200) := by simp only [pow_add]; norm_num; ring
      _ ≤ 2^(4*(s/2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^(s/2))^4 := by rw [← pow_mul, mul_comm]
  have x0 : (0:ℝ) ≤ ((8 * 2^s : ℕ) : ℝ) := by positivity
  set q := ((8 * 2^s : ℕ) : ℝ)^(1/4:ℝ)
  have q4 : q^4 = ((8 * 2^s : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul x0]; norm_num
  have q0 : 0 ≤ q := by positivity
  have lhs0 : 0 ≤ 2 * q * (s:ℝ)^2 := by positivity
  have h4 : (2 * q * (s:ℝ)^2)^4 ≤ (((2^(s/2) : ℕ) : ℝ))^4 := by
    calc (2 * q * (s:ℝ)^2)^4 = 2^4 * q^4 * (s:ℝ)^8 := by ring
      _ = ((2^4 * (8 * 2^s) * s^8 : ℕ) : ℝ) := by rw [q4]; push_cast; ring
      _ ≤ (((2^(s/2))^4 : ℕ) : ℝ) := by exact_mod_cast nat
      _ = _ := by push_cast; ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4

theorem log_lower : ∀ᶠ s : ℕ in atTop, (s:ℝ)/400 ≤ Real.log ((2^(s/200) : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop 800] with s hs
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have l2 := Real.log_two_gt_d9
  have h : (s:ℝ) ≤ 200*((s/200 : ℕ):ℝ) + 200 := by
    have : s ≤ 200*(s/200) + 200 := by omega
    exact_mod_cast this
  have h' : (4:ℝ) ≤ ((s/200 : ℕ):ℝ) := by exact_mod_cast (show 4 ≤ s/200 by omega)
  nlinarith [mul_le_mul_of_nonneg_left l2.le (show (0:ℝ) ≤ ((s/200 : ℕ):ℝ) by positivity)]

end Young.Sieve
