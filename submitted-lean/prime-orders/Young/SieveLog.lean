import Young.EulerLower
import Young.SieveDenominator
import Young.LogPrimeMean

open Finset
namespace Young.Sieve

def sievePrimes (n : ℕ) := (Nat.primesLE n).filter fun p => 5 ≤ p

theorem log_denominator_of_product {n j K : ℕ} (hn : 5 ≤ n)
    (kp : 0 < K) (lo : 1 ≤ j) (hi : j ≤ 2)
    (euler : Real.log n / 3 ≤ ∏ p ∈ sievePrimes n, (p:ℝ)/((p:ℝ)-1))
    {L : ℝ} (lim : 8*Real.log n ≤ L) :
    (Real.log n / 3)^j ≤ 2*G K * denominator (sievePrimes n) j K L := by
  have pos := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have pr : ∀ p ∈ sievePrimes n, p.Prime :=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have large : ∀ p ∈ sievePrimes n, 5 ≤ p := fun p hp => (mem_filter.mp hp).2
  have mean : ∑ p ∈ sievePrimes n, Real.log p / p ≤ 2*Real.log n := by
    apply le_trans _ (sum_log_div_primesLE_le n (by omega))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity))
  apply le_trans (pow_le_pow_left₀ (by positivity) euler j)
  rw [← prod_pow]
  apply denominator_bound pr large kp lo hi (by linarith)
  simp_rw [mul_div_assoc,← mul_sum]
  have hj : (j:ℝ) ≤ 2 := by exact_mod_cast hi
  nlinarith [mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg j)]

theorem log_denominator {n j K : ℕ} (hn : 5 ≤ n)
    (kp : 0 < K) (lo : 1 ≤ j) (hi : j ≤ 2) {L : ℝ} (lim : 8*Real.log n ≤ L) :
    (Real.log n / 3)^j ≤ 2*G K * denominator (sievePrimes n) j K L :=
  log_denominator_of_product hn kp lo hi (log_div_three_le_prod_primes n hn) lim

end Young.Sieve
