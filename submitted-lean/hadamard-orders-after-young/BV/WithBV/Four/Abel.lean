/- Source: claude-review-four, Young/Review/Abel.lean. -/
import WithBV.Four.PrimeAP

/-!
# Weighted prime sums in progressions by partial summation
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem abel (D f : ℕ → ℝ) (y x : ℕ) (h : y + 1 ≤ x) :
    ∑ n ∈ Ioc y x, (D n - D (n-1)) * f n =
      D x * f x - D y * f (y+1) - ∑ n ∈ Ico (y+1) x, D n * (f (n+1) - f n) := by
  induction x, h using Nat.le_induction with
  | base =>
    rw [Nat.Ioc_succ_singleton, sum_singleton, Ico_self, sum_empty, Nat.add_sub_cancel]
    ring
  | succ x hx ih =>
    rw [sum_Ioc_succ_top (by omega), ih, sum_Ico_succ_top hx, Nat.add_sub_cancel]
    ring

/-- `log p` at primes `p = a mod N`. -/
noncomputable def δp (N : ℕ) (a : ZMod N) (n : ℕ) : ℝ :=
  if a = (n : ZMod N) ∧ n.Prime then log (n:ℝ) else 0

theorem thetaAP_succ (N : ℕ) (a : ZMod N) (n : ℕ) :
    thetaAP (n+1) N a = thetaAP n N a + δp N a (n+1) := by
  unfold thetaAP δp
  rw [sum_Icc_succ_top (by omega)]

/-- Partial summation against `θ(x; N, a)`. -/
theorem weighted (A : ℕ) (B : ℝ) (hB : 0 < B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y : ℕ in atTop,
    ∀ x : ℕ, y + 1 ≤ x → ∀ (N : ℕ) [NeZero N], (N:ℝ) ≤ log y ^ B → ∀ a : (ZMod N)ˣ,
    ∀ (f : ℕ → ℝ) (V : ℝ), ∑ n ∈ Ico (y+1) x, |f (n+1) - f n| ≤ V →
      |∑ n ∈ Ioc y x, δp N a n * f n - (∑ n ∈ Ioc y x, f n) / N.totient| ≤
        C * x / log y ^ A * (|f x| + |f (y+1)| + V) := by
  obtain ⟨C, C0, ev⟩ := thetaAP_asymp A B hB
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp ev
  refine ⟨C, C0, ?_⟩
  filter_upwards [eventually_ge_atTop (max n0 3)] with y hy x hyx N _ hN a f V hV
  have y3 : 3 ≤ y := le_of_max_le_right hy
  have yn0 : n0 ≤ y := le_of_max_le_left hy
  have y3r : (3:ℝ) ≤ y := by exact_mod_cast y3
  have ly : 0 < log (y:ℝ) := log_pos (by linarith)
  have N1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have φ0 : (0:ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr N1
  set D : ℕ → ℝ := fun n => thetaAP n N a - n / N.totient
  have Db : ∀ n, y ≤ n → n ≤ x → |D n| ≤ C * x / log y ^ A := by
    intro n hn hnx
    have nr : (y:ℝ) ≤ n := by exact_mod_cast hn
    have xr : (n:ℝ) ≤ x := by exact_mod_cast hnx
    have ln : log (y:ℝ) ≤ log n := log_le_log (by linarith) nr
    have hN' : (N:ℝ) ≤ log n ^ B := hN.trans (rpow_le_rpow ly.le ln hB.le)
    have := hn0 n (yn0.trans hn) N hN' a
    refine this.trans ?_
    have lnp : 0 < log (n:ℝ) := lt_of_lt_of_le ly ln
    rw [div_le_div_iff₀ (pow_pos lnp A) (pow_pos ly A)]
    have h1 : log (y:ℝ) ^ A ≤ log n ^ A := pow_le_pow_left₀ ly.le ln A
    calc C * n * log (y:ℝ) ^ A ≤ C * x * log (y:ℝ) ^ A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left xr C0) (pow_pos ly A).le
      _ ≤ C * x * log n ^ A := mul_le_mul_of_nonneg_left h1 (by positivity)
  have inc : ∀ n ∈ Ioc y x, (D n - D (n-1)) * f n = δp N a n * f n - f n / N.totient := by
    intro n hn
    have n1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [D, Nat.add_sub_cancel, thetaAP_succ]
    push_cast
    field_simp
    ring
  have e : ∑ n ∈ Ioc y x, δp N a n * f n - (∑ n ∈ Ioc y x, f n) / N.totient =
      ∑ n ∈ Ioc y x, (D n - D (n-1)) * f n := by
    rw [sum_congr rfl inc, sum_sub_distrib, sum_div]
  rw [e, abel D f y x hyx]
  set Dm := C * x / log y ^ A
  have Dm0 : 0 ≤ Dm := by positivity
  have mid : |∑ n ∈ Ico (y+1) x, D n * (f (n+1) - f n)| ≤ Dm * V := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ico (y+1) x, |D n * (f (n+1) - f n)|
        ≤ ∑ n ∈ Ico (y+1) x, Dm * |f (n+1) - f n| := sum_le_sum fun n hn => by
          rw [abs_mul]
          obtain ⟨h1, h2⟩ := mem_Ico.mp hn
          exact mul_le_mul_of_nonneg_right (Db n (by omega) h2.le) (abs_nonneg _)
      _ = Dm * ∑ n ∈ Ico (y+1) x, |f (n+1) - f n| := (mul_sum ..).symm
      _ ≤ Dm * V := mul_le_mul_of_nonneg_left hV Dm0
  have t1 : |D x * f x| ≤ Dm * |f x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Db x (by omega) le_rfl) (abs_nonneg _)
  have t2 : |D y * f (y+1)| ≤ Dm * |f (y+1)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Db y le_rfl (by omega)) (abs_nonneg _)
  have tri := abs_sub (D x * f x - D y * f (y+1)) (∑ n ∈ Ico (y+1) x, D n * (f (n+1) - f n))
  have tri2 := abs_sub (D x * f x) (D y * f (y+1))
  nlinarith

end Young.Review
