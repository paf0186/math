/- Source: claude-lean-analytic, Young/Explicit3/SingSeries.lean. -/
/-
The truncated singular series for `p₃ = p₁ + 2p₂ + 2` (`Young.Linear.A`, LinKappa.lean):
real, with `9/16 ≤ ∑_{q ≤ Q} A(q) ≤ 4 (1 + log Q)` for `Q ≥ 6` (`q = 1, 2, 3, 6` give `9/16`).
-/
import WithBV.Explicit3.MajorW
import Mathlib.NumberTheory.Harmonic.Bounds

open Real Complex Finset

namespace Young.Explicit3

noncomputable section

theorem A_three : Young.Linear.A 3 = 1 / 32 := by
  rw [Young.Linear.A_odd (by decide), ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    Nat.totient_prime Nat.prime_three]
  norm_num

theorem A_six : Young.Linear.A 6 = 1 / 32 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Young.Linear.A_two_odd (by decide),
    ArithmeticFunction.moebius_apply_prime Nat.prime_three, Nat.totient_prime Nat.prime_three]
  norm_num

theorem sing_series {Q : ℝ} (hQ : 6 ≤ Q) :
    ∃ s : ℝ, (∑ q ∈ Icc 1 ⌊Q⌋₊, Young.Linear.A q) = s ∧ 9 / 16 ≤ s ∧
      s ≤ 4 * (1 + Real.log Q) := by
  set n := ⌊Q⌋₊
  have n6 : 6 ≤ n := Nat.le_floor (by exact_mod_cast hQ)
  have hr : ∀ q ∈ Icc 1 n, Young.Linear.A q = ((Young.Linear.A q).re : ℂ) ∧
      0 ≤ (Young.Linear.A q).re ∧ (Young.Linear.A q).re ≤ 4 / q := by
    intro q hq
    have q1 := (mem_Icc.mp hq).1
    obtain ⟨r, hA, h0, h1⟩ := Young.Linear.A_real q q1
    have re : (Young.Linear.A q).re = r := by rw [hA]; simp
    rw [re]
    refine ⟨hA, h0, h1.trans ?_⟩
    have t := RHDirect.Vinogradov.inv_totient_sq_le_four_div_mul_sqrt q1
    have qp : (1 : ℝ) ≤ q := by exact_mod_cast q1
    have sq : 1 ≤ Real.sqrt q := by rw [Real.one_le_sqrt]; exact qp
    refine t.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨∑ q ∈ Icc 1 n, (Young.Linear.A q).re, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_sum]; exact sum_congr rfl fun q hq => (hr q hq).1
  · have sub : ({1, 2, 3, 6} : Finset ℕ) ⊆ Icc 1 n := by
      intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> simp <;> omega
    have := sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => (hr q hq).2.1)
    rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
      Young.Linear.A_one, Young.Linear.A_two, A_three, A_six] at this
    norm_num at this ⊢
    linarith
  · have h1 : ∑ q ∈ Icc 1 n, (Young.Linear.A q).re ≤ ∑ q ∈ Icc 1 n, 4 / (q : ℝ) :=
      sum_le_sum fun q hq => (hr q hq).2.2
    have h2 : ∑ q ∈ Icc 1 n, 4 / (q : ℝ) = 4 * (harmonic n : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
      refine sum_congr rfl fun q _ => ?_
      push_cast; ring
    have h3 := harmonic_le_one_add_log n
    have h4 : Real.log n ≤ Real.log Q :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (Nat.floor_le (by linarith))
    linarith

end

end Young.Explicit3
