/- Source: claude-young-review, Review/Almost/QPairAux.lean. -/
import WithBV.Review.Almost.DiagBound
import WithBV.Review.Almost.QParam

/-! Size facts and the prime divisors of the sieve modulus for the q-pair count. -/

open Finset Real Filter

namespace Review.Almost

/-- `1000 Delta Y^2 sqrt(2X+1) <= X` for large `X`. -/
theorem ev_qpair_size : ∀ᶠ X : ℕ in atTop,
    1000 * (Δ X : ℝ) * Y X ^ 2 * sqrt (2 * X + 1) ≤ X := by
  filter_upwards [eventually_ge_atTop 1, ev_loglog_ge 0,
    tendsto_logX.eventually_ge_atTop ((10 : ℝ) ^ (10 : ℝ))] with X hX hll hbig
  set l := log (X : ℝ)
  have X1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) hbig
  have big : (10 : ℝ) ≤ l := le_trans (by
    have : (10 : ℝ) ^ (1 : ℝ) ≤ (10 : ℝ) ^ (10 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa using this) hbig
  have hX : (X : ℝ) = exp l := (exp_log (by linarith)).symm
  -- Delta <= 2 l
  have Δb : (Δ X : ℝ) ≤ 2 * l := by
    have h1 : (Δ X : ℝ) ≤ 2 * (log l + 1) := Δ_le X hll
    have : log l ≤ l - 1 := log_le_sub_one_of_pos l0
    linarith
  -- Y^2 <= exp(l/5)
  have Y2 : Y X ^ 2 ≤ exp (l / 5) := by
    have split : l ^ (9 / 10 : ℝ) * l ^ (1 / 10 : ℝ) = l := by
      rw [← rpow_add l0]; norm_num
    have ten : (10 : ℝ) ≤ l ^ (1 / 10 : ℝ) := by
      have := rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rwa [← rpow_mul (by norm_num), show (10 : ℝ) * (1 / 10) = 1 by norm_num, rpow_one] at this
    have p0 : 0 ≤ l ^ (9 / 10 : ℝ) := rpow_nonneg l0.le _
    have : 2 * l ^ (9 / 10 : ℝ) ≤ l / 5 := by nlinarith
    rw [show Y X ^ 2 = exp (2 * l ^ (9 / 10 : ℝ)) by
      rw [show Y X = exp (l ^ (9 / 10 : ℝ)) from rfl, ← exp_nat_mul]; norm_num]
    exact exp_le_exp.mpr this
  -- sqrt(2X+1) <= 2 exp(l/2)
  have sq : sqrt (2 * X + 1) ≤ 2 * exp (l / 2) := by
    rw [sqrt_le_left (by positivity)]
    have : exp (l / 2) ^ 2 = X := by rw [← exp_nat_mul, hX]; norm_num; ring_nf
    nlinarith
  -- 4000 l <= exp(3l/10)
  have e3 : 4000 * l ≤ exp (3 * l / 10) := by
    have := pow_div_factorial_le_exp (3 * l / 10) (by positivity) 2
    norm_num [Nat.factorial] at this
    nlinarith
  have Δ0 : (0 : ℝ) ≤ Δ X := by positivity
  calc 1000 * (Δ X : ℝ) * Y X ^ 2 * sqrt (2 * X + 1)
      ≤ 1000 * (2 * l) * exp (l / 5) * (2 * exp (l / 2)) := by gcongr
    _ = (4000 * l) * (exp (l / 5) * exp (l / 2)) := by ring
    _ ≤ exp (3 * l / 10) * (exp (l / 5) * exp (l / 2)) := by gcongr
    _ = X := by rw [← exp_add, ← exp_add, hX]; ring_nf

theorem G_two : Review.Elementary.G 2 = 3 := by
  rw [Review.Elementary.G_prime Nat.prime_two]; norm_num

/-- Prime divisors of `(D l')(D l)(D w)` with `D` a power of two, `l | L`,
`l' | L'`, `g w = 2h`, lie among those of `2 L L' h`. -/
theorem G_modulus_le {L L' l l' g j : ℕ} {w h : ℤ} (hL : 0 < L) (hL' : 0 < L') (hh : h ≠ 0)
    (dl : l ∣ L) (dl' : l' ∣ L') (hw : (g : ℤ) * w = 2 * h) :
    Review.Elementary.G (((2 ^ j * l' : ℕ) : ℤ) * ((2 ^ j * l : ℕ) : ℤ) * ((2 ^ j : ℕ) * w)).natAbs ≤
      3 * Review.Elementary.G (L * L' * h.natAbs) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hh (by linarith)
  have nz : L * L' * h.natAbs ≠ 0 := by
    have : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
    positivity
  have sub : (((2 ^ j * l' : ℕ) : ℤ) * ((2 ^ j * l : ℕ) : ℤ) * ((2 ^ j : ℕ) * w)).natAbs.primeFactors ⊆
      (2 * (L * L' * h.natAbs)).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    obtain ⟨pp, pd, -⟩ := hp
    refine ⟨pp, ?_, by positivity⟩
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at pd
    simp only [Int.natAbs_natCast] at pd
    have p2 : p ∣ 2 ^ j → p ∣ 2 * (L * L' * h.natAbs) := fun d =>
      (pp.dvd_of_dvd_pow d).trans (dvd_mul_right _ _)
    rcases (Nat.Prime.dvd_mul pp).mp pd with d | d
    · rcases (Nat.Prime.dvd_mul pp).mp d with d | d
      · rcases (Nat.Prime.dvd_mul pp).mp d with d | d
        · exact p2 d
        · exact (d.trans dl').trans ⟨2 * L * h.natAbs, by ring⟩
      · rcases (Nat.Prime.dvd_mul pp).mp d with d | d
        · exact p2 d
        · exact (d.trans dl).trans ⟨2 * L' * h.natAbs, by ring⟩
    · rcases (Nat.Prime.dvd_mul pp).mp d with d | d
      · exact p2 d
      · -- p | w and g w = 2h
        have : p ∣ (2 * h).natAbs := by
          rw [← hw, Int.natAbs_mul]; exact dvd_mul_of_dvd_right d _
        rw [Int.natAbs_mul] at this
        simp only [Int.reduceAbs] at this
        rcases (Nat.Prime.dvd_mul pp).mp this with d2 | d2
        · exact d2.trans (dvd_mul_right _ _)
        · exact d2.trans ⟨2 * L * L', by ring⟩
  calc _ ≤ Review.Elementary.G (2 * (L * L' * h.natAbs)) := Review.Elementary.G_mono sub
    _ ≤ Review.Elementary.G 2 * Review.Elementary.G (L * L' * h.natAbs) :=
        Review.Elementary.G_mul_le (by norm_num) nz
    _ = 3 * Review.Elementary.G (L * L' * h.natAbs) := by rw [G_two]

end Review.Almost
