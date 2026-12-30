/- Source: claude-review-four, Young/Review/CMSums.lean. -/
import WithBV.Four.CMCrt

/-!
# The two prime sums of the main term in (eq:class)

`sum_{X <= p <= 1.01X, p = ρ (N)} log p (p + 1/2) = (1.01^2 - 1) X^2/(2 φ(N)) + O(X^2/(log X)^A)`
and `sum_{L in [7Y, 7.01Y], L - 1 = ρ (N)} λ(L-1)/L = log(7.01/7)/φ(N) + O((log X)^(-A))`
for `N <= (log X)^B`, by partial summation against Siegel-Walfisz.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem sum_half (y x : ℕ) (h : y ≤ x) :
    ∑ n ∈ Ioc y x, ((n:ℝ) + 1/2) = ((x:ℝ)^2 - y^2)/2 + (x - y) := by
  induction x, h using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_Ioc_succ_top hx, ih]; push_cast; ring

theorem log_step (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n:ℝ) + 1) ≤ log ((n:ℝ) + 1) - log n ∧ log ((n:ℝ) + 1) - log n ≤ 1 / n := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [← log_div (by positivity) n0.ne']
  constructor
  · have := Real.one_sub_inv_le_log_of_pos (x := ((n:ℝ) + 1) / n) (by positivity)
    rw [inv_div] at this
    have e : 1 - (n:ℝ) / (n + 1) = 1 / (n + 1) := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos (x := ((n:ℝ) + 1) / n) (by positivity)
    have e : ((n:ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith

/-- `0 <= sum_{a <= L <= b} 1/L - log(b/a) <= 1/a`. -/
theorem harm_log (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ ∑ L ∈ Icc a b, 1 / (L:ℝ) - (log b - log a) ∧
      ∑ L ∈ Icc a b, 1 / (L:ℝ) - (log b - log a) ≤ 1 / a := by
  have key : ∀ b, a ≤ b → 0 ≤ ∑ L ∈ Icc a b, 1 / (L:ℝ) - (log ((b:ℝ) + 1) - log a) ∧
      ∑ L ∈ Icc a b, 1 / (L:ℝ) - (log b - log a) ≤ 1 / a := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      rw [Icc_self, sum_singleton]
      have := (log_step a ha).2
      constructor <;> linarith
    | succ b hb ih =>
      rw [sum_Icc_succ_top (by omega)]
      have s1 := log_step (b + 1) (by omega)
      have s2 := log_step b (by omega)
      push_cast at s1 ⊢
      constructor <;> linarith [ih.1, ih.2]
  obtain ⟨k1, k2⟩ := key b hab
  have := (log_step b (by omega)).1
  have : (0:ℝ) ≤ 1 / ((b:ℝ) + 1) := by positivity
  exact ⟨by linarith, k2⟩

/-- `abs(sum_{⌈7Y⌉ <= L <= ⌊7.01Y⌋} 1/L - log(7.01/7)) <= 1/Y`. -/
theorem harm_window {Y : ℝ} (hY : 1000 ≤ Y) :
    |∑ L ∈ Icc ⌈7 * Y⌉₊ ⌊7.01 * Y⌋₊, 1 / (L:ℝ) - log (7.01/7)| ≤ 1 / Y := by
  set a := ⌈7 * Y⌉₊
  set b := ⌊7.01 * Y⌋₊
  have Y0 : 0 < Y := by linarith
  have a1 : 7 * Y ≤ a := Nat.le_ceil _
  have a2 : (a:ℝ) < 7 * Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have b1 : (b:ℝ) ≤ 7.01 * Y := Nat.floor_le (by linarith)
  have b2 : 7.01 * Y < b + 1 := Nat.lt_floor_add_one _
  have ha : 1 ≤ a := by
    have : (1:ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hab : a ≤ b := by
    have : (a:ℝ) ≤ b := by linarith
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := harm_log a b ha hab
  have a0 : (0:ℝ) < a := by linarith
  have b0 : (0:ℝ) < b := by linarith
  -- `log b - log a` against `log(7.01/7)`
  have up : log b - log a ≤ log (7.01/7) := by
    rw [← log_div b0.ne' a0.ne']
    exact log_le_log (by positivity) (by rw [div_le_div_iff₀ a0 (by norm_num)]; nlinarith)
  have lo : log (7.01/7) - 2 / (3 * Y) ≤ log b - log a := by
    rw [← log_div b0.ne' a0.ne']
    set x := 1 / (3 * Y)
    have x0 : 0 < x := by positivity
    have x1 : x ≤ 1/2 := by simp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have r : (7.01/7) * (1 - x) ≤ (b:ℝ) / a := by
      rw [le_div_iff₀ a0]
      simp only [x]
      have : (7.01:ℝ)/7 * (1 - 1 / (3 * Y)) * a ≤ 7.01/7 * (1 - 1/(3*Y)) * (7 * Y + 1) := by
        apply mul_le_mul_of_nonneg_left a2.le
        have : 1 / (3 * Y) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
      refine this.trans ?_
      have e : (7.01:ℝ)/7 * (1 - 1/(3*Y)) * (7 * Y + 1) = 7.01 * Y + 7.01/7 - 7.01/3 - 7.01/(21*Y) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ 7.01 / (21 * Y) := by positivity
      linarith
    have l1 : log ((7.01/7) * (1 - x)) = log (7.01/7) + log (1 - x) :=
      log_mul (by norm_num) (by linarith)
    have l2 : -(2 * x) ≤ log (1 - x) := by
      have := Real.one_sub_inv_le_log_of_pos (x := 1 - x) (by linarith)
      have : 1 - (1 - x)⁻¹ ≥ -(2 * x) := by
        rw [ge_iff_le, ← sub_nonneg]
        have : (1 - x)⁻¹ ≤ 1 + 2 * x := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
        linarith
      linarith
    have := log_le_log (by have : 0 < 1 - x := by linarith
                           positivity) r
    have e2 : 2 / (3 * Y) = 2 * x := by simp only [x]; ring
    linarith
  have ia : 1 / (a:ℝ) ≤ 1 / (7 * Y) := one_div_le_one_div_of_le (by positivity) a1
  rw [abs_le]
  constructor
  · have : 2 / (3 * Y) ≤ 1 / Y := by rw [div_le_div_iff₀ (by positivity) Y0]; linarith
    linarith
  · have : 1 / (7 * Y) ≤ 1 / Y := one_div_le_one_div_of_le Y0 (by linarith)
    linarith

end Young.Review
