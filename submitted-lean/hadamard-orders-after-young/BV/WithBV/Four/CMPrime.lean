/- Source: claude-review-four, Young/Review/CMPrime.lean. -/
import WithBV.Four.CMSums

/-!
# The prime sums of the main term in (eq:class)
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem four_le_sq {X : ℝ} (A : ℕ) (hX : 16 ≤ X) (hlo : log X ^ A ≤ 1/4 * √X) :
    4 * X ≤ X^2 / log X ^ A := by
  have lX : 0 < log X := log_pos (by linarith)
  rw [le_div_iff₀ (pow_pos lX A)]
  have sX : √X ≤ X := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  calc 4 * X * log X ^ A ≤ 4 * X * (1/4 * √X) := mul_le_mul_of_nonneg_left hlo (by linarith)
    _ = X * √X := by ring
    _ ≤ X * X := mul_le_mul_of_nonneg_left sX (by linarith)
    _ = X ^ 2 := by ring

set_option maxHeartbeats 1000000 in
/-- `sum_{X <= p <= 1.01X, p = ρ (N)} log p (p + 1/2)`. -/
theorem SP_asymp (A B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (N : ℕ) [NeZero N], (N:ℝ) ≤ log X ^ B → ∀ ρ : (ZMod N)ˣ,
      |∑ n ∈ Icc ⌈X⌉₊ ⌊1.01 * X⌋₊, δp N ρ n * ((n:ℝ) + 1/2) -
        (1.01^2 - 1) * X^2 / (2 * N.totient)| ≤ C * X^2 / log X ^ A := by
  obtain ⟨Cw, Cw0, ev⟩ := weighted A ((B:ℝ) + 1) (by positivity)
  obtain ⟨y0, hy0⟩ := eventually_atTop.mp ev
  refine ⟨8 * 2^A * Cw + 1, by positivity, ?_⟩
  have lo := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num : (0:ℝ) < 1/2)).bound
    (c := 1/4) (by norm_num)
  filter_upwards [eventually_ge_atTop ((y0:ℝ) + 2), eventually_ge_atTop (exp (2^(B+1))),
    eventually_ge_atTop 1000, lo] with X hX0 hXB hX1 hlo N _ hN ρ
  have X0 : 0 < X := by linarith
  have lX : 2^(B+1) ≤ log X := by simpa using log_le_log (exp_pos _) hXB
  have lX1 : 1 ≤ log X := le_trans (one_le_pow₀ (by norm_num)) lX
  set a := ⌈X⌉₊
  set x := ⌊1.01 * X⌋₊
  have a1 : X ≤ a := Nat.le_ceil X
  have a2 : (a:ℝ) < X + 1 := Nat.ceil_lt_add_one X0.le
  have x1 : (x:ℝ) ≤ 1.01 * X := Nat.floor_le (by linarith)
  have x2 : 1.01 * X < x + 1 := Nat.lt_floor_add_one _
  have a1n : 1 ≤ a := by have : (1:ℝ) ≤ a := by linarith
                         exact_mod_cast this
  set y := a - 1
  have yr : (y:ℝ) = a - 1 := by simp only [y]; rw [Nat.cast_sub a1n]; simp
  have hyx : y + 1 ≤ x := by
    have : (a:ℝ) ≤ x := by linarith
    have : a ≤ x := by exact_mod_cast this
    omega
  have hy : y0 ≤ y := by
    have : (y0:ℝ) ≤ y := by rw [yr]; linarith
    exact_mod_cast this
  have Ioc_eq : Icc a x = Ioc y x := by ext n; simp only [mem_Icc, mem_Ioc, y]; omega
  -- the modulus condition at `y`
  have ly : log X / 2 ≤ log (y:ℝ) := by
    have : X / 2 ≤ y := by rw [yr]; linarith
    have := log_le_log (by positivity) this
    rw [log_div X0.ne' (by norm_num)] at this
    have : log (2:ℝ) ≤ log X / 2 := by
      have l2 : log (2:ℝ) < 1 := by have := log_two_lt_d9; linarith
      have : (2:ℝ) ≤ 2^(B+1) := by
        calc (2:ℝ) = 2^1 := by norm_num
          _ ≤ 2^(B+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    linarith
  have hN' : (N:ℝ) ≤ log (y:ℝ) ^ ((B:ℝ) + 1) := by
    rw [show ((B:ℝ) + 1) = ((B + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    refine hN.trans ?_
    calc log X ^ B ≤ (log X / 2) ^ (B + 1) := by
          rw [div_pow, pow_succ, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left lX (by positivity)
      _ ≤ log (y:ℝ) ^ (B + 1) := pow_le_pow_left₀ (by positivity) ly _
  -- partial summation with `f n = n + 1/2`
  have hV : ∑ n ∈ Ico (y+1) x, |((n+1:ℕ):ℝ) + 1/2 - ((n:ℝ) + 1/2)| ≤ x := by
    have : ∀ n ∈ Ico (y+1) x, |((n+1:ℕ):ℝ) + 1/2 - ((n:ℝ) + 1/2)| = 1 := fun n _ => by
      push_cast; ring_nf; simp
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    have : ((x - (y+1) : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.sub_le x (y+1)
    exact this
  have w := hy0 y hy x hyx N hN' ρ (fun n => (n:ℝ) + 1/2) x hV
  rw [Ioc_eq]
  -- the main term
  have mainE : |(∑ n ∈ Ioc y x, ((n:ℝ) + 1/2)) / N.totient -
      (1.01^2 - 1) * X^2 / (2 * N.totient)| ≤ 4 * X := by
    rw [sum_half y x (by omega), yr]
    have φ1 : (1:ℝ) ≤ N.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    rw [show (1.01^2 - 1) * X^2 / (2 * N.totient) = ((1.01^2 - 1) * X^2 / 2) / N.totient by
      field_simp]
    have φ0 : (0:ℝ) < N.totient := by linarith
    rw [← sub_div, abs_div, abs_of_pos φ0, div_le_iff₀ φ0]
    have : |((x:ℝ)^2 - (a - 1)^2)/2 + (x - (a - 1)) - (1.01^2 - 1) * X^2 / 2| ≤ 4 * X := by
      rw [abs_le]; constructor <;> nlinarith
    calc _ ≤ 4 * X := this
      _ ≤ 4 * X * N.totient := le_mul_of_one_le_right (by linarith) φ1
  have lyA : (log X / 2) ^ A ≤ log (y:ℝ) ^ A := pow_le_pow_left₀ (by positivity) ly A
  have lXA : 0 < log X ^ A := by positivity
  have errE : Cw * x / log (y:ℝ) ^ A * (|(x:ℝ) + 1/2| + |((y+1:ℕ):ℝ) + 1/2| + x) ≤
      4.04 * 2^A * Cw * X^2 / log X ^ A := by
    have f1 : |(x:ℝ) + 1/2| + |((y+1:ℕ):ℝ) + 1/2| + x ≤ 4 * X := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      push_cast; rw [yr]; linarith
    have l1 : 0 < (log X / 2) ^ A := by positivity
    calc Cw * x / log (y:ℝ) ^ A * (|(x:ℝ) + 1/2| + |((y+1:ℕ):ℝ) + 1/2| + x)
        ≤ Cw * (1.01 * X) / (log X / 2) ^ A * (4 * X) := by
          gcongr
      _ = 4.04 * 2^A * Cw * X^2 / log X ^ A := by rw [div_pow]; field_simp; ring
  have small : 4 * X ≤ X^2 / log X ^ A := by
    rw [Real.norm_of_nonneg (rpow_nonneg (log_nonneg (by linarith)) _),
      Real.norm_of_nonneg (rpow_nonneg X0.le _), rpow_natCast,
      ← sqrt_eq_rpow] at hlo
    exact four_le_sq A (by linarith) hlo
  have tri := abs_sub_le (∑ n ∈ Ioc y x, δp N ρ n * ((n:ℝ) + 1/2))
    ((∑ n ∈ Ioc y x, ((n:ℝ) + 1/2)) / N.totient) ((1.01^2 - 1) * X^2 / (2 * N.totient))
  have e2 : (8 * 2^A * Cw + 1) * X^2 / log X ^ A =
      8 * 2^A * Cw * X^2 / log X ^ A + X^2 / log X ^ A := by ring
  have e3 : 4.04 * 2^A * Cw * X^2 / log X ^ A ≤ 8 * 2^A * Cw * X^2 / log X ^ A := by
    gcongr; norm_num
  rw [e2]
  linarith

end Young.Review
