/- Source: claude-review-four, Young/Review/LogSum.lean. -/
import WithBV.Four.ModelBands

/-!
# `sum_{p <= 2^K} log p / p <= 2 log 4 * K` (Chebyshev)
-/

open Finset Real
namespace Young.Review.LogSum

theorem dyadic_log (t : ℕ) (ht : 1 ≤ t) :
    ∑ p ∈ (Ioc t (2*t)).filter Nat.Prime, log (p:ℝ) / p ≤ 2 * log 4 := by
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have each : ∀ p ∈ (Ioc t (2*t)).filter Nat.Prime, log (p:ℝ) / p ≤ log p / t := by
    intro p hp
    have hpt : (t:ℝ) < p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
    have lp : 0 ≤ log (p:ℝ) := log_nonneg (by linarith)
    exact div_le_div_of_nonneg_left lp (by linarith) hpt.le
  have th : ∑ p ∈ (Ioc t (2*t)).filter Nat.Prime, log (p:ℝ) ≤ log 4 * (2*t) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := 2*t) (by positivity))
    rw [Chebyshev.theta]
    have : ⌊(2*t:ℝ)⌋₊ = 2*t := by exact_mod_cast Nat.floor_natCast (2*t)
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (Ioc_subset_Ioc_left (Nat.zero_le t))) fun p hp _ =>
        log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  calc _ ≤ ∑ p ∈ (Ioc t (2*t)).filter Nat.Prime, log (p:ℝ) / t := sum_le_sum each
    _ = (∑ p ∈ (Ioc t (2*t)).filter Nat.Prime, log (p:ℝ)) / t := (sum_div ..).symm
    _ ≤ log 4 * (2*t) / t := div_le_div_of_nonneg_right th (by positivity)
    _ = 2 * log 4 := by field_simp

/-- `sum_{p <= 2^K} log p / p <= 2 log 4 * K`. -/
theorem log_sum (K : ℕ) :
    ∑ p ∈ (Ioc 1 (2^K)).filter Nat.Prime, log (p:ℝ) / p ≤ 2 * log 4 * K := by
  have tel := Bands.tele2 (fun p => if p.Prime then log (p:ℝ) / p else 0) 1 K
  simp only [mul_one] at tel
  rw [sum_filter, tel]
  calc _ ≤ ∑ i ∈ range K, 2 * log 4 := by
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter]; exact dyadic_log _ Nat.one_le_two_pow
    _ = 2 * log 4 * K := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Young.Review.LogSum
