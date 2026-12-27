import Mathlib

namespace Young.Sieve

open Finset

/-- The harmonic sum up to `n` is at most the Euler product over primes up to `n`. -/
theorem harmonic_le_prod_primesLE (n : ℕ) :
    (harmonic n : ℝ) ≤ ∏ p ∈ Nat.primesLE n, (p : ℝ) / ((p : ℝ) - 1) := by
  let f : ℕ →* ℝ :=
    { toFun := fun m => (m : ℝ)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by push_cast; exact mul_inv _ _ }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hs :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (n + 1)).2
  have hprod : ∏ p ∈ (n + 1).primesBelow, (1 - f p)⁻¹
      = ∏ p ∈ Nat.primesLE n, (p : ℝ) / ((p : ℝ) - 1) := by
    have hset : (n + 1).primesBelow = Nat.primesLE n := by
      ext p
      simp [Nat.mem_primesBelow, Nat.mem_primesLE]
    rw [hset]
    refine prod_congr rfl fun p hp => ?_
    have h1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (p : ℝ) ≠ 0 := by linarith
    change (1 - (p : ℝ)⁻¹)⁻¹ = _
    rw [show 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p by field_simp, inv_div]
  rw [hprod] at hs
  have hmem : ∀ m ∈ Icc 1 n, m ∈ (n + 1).smoothNumbers := fun m hm =>
    Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hm).1 (Nat.lt_succ_of_le (mem_Icc.mp hm).2)
  have hle := sum_le_hasSum ((Icc 1 n).subtype (· ∈ (n + 1).smoothNumbers))
    (fun m _ => show (0 : ℝ) ≤ ((m : ℕ) : ℝ)⁻¹ by positivity) hs
  have hsum := sum_subtype_of_mem (fun m : ℕ => (m : ℝ)⁻¹) hmem
  rw [harmonic_eq_sum_Icc]
  push_cast
  exact hsum.symm.trans_le hle

theorem log_div_three_le_prod_primes (n : ℕ) (hn : 5 ≤ n) :
    Real.log n / 3 ≤
      ∏ p ∈ (Nat.primesLE n).filter (fun p => 5 ≤ p), (p : ℝ) / ((p : ℝ) - 1) := by
  have hlog : Real.log n ≤ harmonic n :=
    (Real.log_le_log (by positivity) (by push_cast; linarith)).trans (log_add_one_le_harmonic n)
  have hsmall : (Nat.primesLE n).filter (fun p => ¬ 5 ≤ p) = {2, 3} := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hp⟩, h5⟩
      have : p < 5 := by omega
      interval_cases p <;> revert hp <;> norm_num
    · rintro (rfl | rfl) <;> norm_num <;> omega
  have hsplit := prod_filter_mul_prod_filter_not (Nat.primesLE n) (fun p => 5 ≤ p)
    (fun p => (p : ℝ) / ((p : ℝ) - 1))
  rw [hsmall, prod_pair (by norm_num)] at hsplit
  have := harmonic_le_prod_primesLE n
  rw [← hsplit] at this
  have h3 : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 1) * (((3 : ℕ) : ℝ) / ((3 : ℕ) - 1)) = 3 := by norm_num
  rw [h3] at this
  linarith

end Young.Sieve
