import Mathlib

namespace Young.Sieve

/-- `p ^ k` divides `(p * k)!` for positive `p`. -/
theorem pow_dvd_factorial_mul {p : ℕ} (hp : 0 < p) (k : ℕ) :
    p ^ k ∣ (p * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (mul_dvd_mul ih (Nat.dvd_factorial hp le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- Counting prime divisors of `n!`. -/
theorem prod_primesLE_pow_dvd_factorial (n : ℕ) :
    ∏ p ∈ Nat.primesLE n, p ^ (n / p) ∣ n.factorial := by
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2).mpr hpq))
  · intro p hp
    exact (pow_dvd_factorial_mul (Nat.mem_primesLE.mp hp).2.pos _).trans
      (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))

theorem sum_floor_mul_log_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log n.factorial := by
  have hpos : ∀ p ∈ Nat.primesLE n, 0 < p ^ (n / p) := fun p hp =>
    pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  have hle := Nat.le_of_dvd n.factorial_pos (prod_primesLE_pow_dvd_factorial n)
  calc ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p
      = Real.log ((∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · simp only [Nat.cast_pow, Real.log_pow]
        · intro p hp
          exact_mod_cast (hpos p hp).ne'
    _ ≤ Real.log n.factorial :=
        Real.log_le_log (by exact_mod_cast Finset.prod_pos hpos) (by exact_mod_cast hle)

theorem sum_log_div_primesLE_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ 2 * Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac : Real.log n.factorial ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast n.factorial_pos)
      (by exact_mod_cast n.factorial_le_pow)
  have hterm : ∀ p ∈ Nat.primesLE n,
      (n : ℝ) * (Real.log p / p) ≤ 2 * (((n / p : ℕ) : ℝ) * Real.log p) := by
    intro p hp
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hfloor : (n : ℝ) / p ≤ 2 * ((n / p : ℕ) : ℝ) := by
      rw [div_le_iff₀ hp0]
      have h1 : 1 ≤ n / p := (Nat.one_le_div_iff hpp.pos).mpr hpn
      have h2 := Nat.div_add_mod n p
      have h3 := Nat.mod_lt n hpp.pos
      have h4 : n ≤ 2 * (n / p) * p := by nlinarith
      exact_mod_cast h4
    calc (n : ℝ) * (Real.log p / p) = n / p * Real.log p := by ring
      _ ≤ 2 * ((n / p : ℕ) : ℝ) * Real.log p :=
        mul_le_mul_of_nonneg_right hfloor (Real.log_natCast_nonneg p)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have := sum_floor_mul_log_le n
  refine le_of_mul_le_mul_left ?_ hn0
  linarith

end Young.Sieve
