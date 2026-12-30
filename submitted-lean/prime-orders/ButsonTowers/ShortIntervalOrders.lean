import ButsonTowers.ShortIntervalInsertion
import ButsonTowers.ShortIntervalPrimeFactors

namespace ButsonTowers.ShortIntervalBound
open ShortIntervalLengths

/-- All four packet rules are constructions. The single external premise
states that sufficiently large integers have three positive smooth summands. -/
theorem uniform_dyadic_orders_of_three_smooth_summands
    {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) : UniformDyadicOrders :=
  dyadic_orders_from_smooth packetAt_product packetAt_insert
    (threeSmooth_of_primeSmooth (primeSmooth_of_logSmooth smooth))

/-- The short interval contains an actual real Hadamard order. -/
theorem hadamard_orders_in_short_intervals {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∃ n : ℕ, HadamardExists n ∧
      x < n ∧ (n:ℝ) ≤ x + 2^(C*3^logStar x) :=
  (uniform_dyadic_orders_of_three_smooth_summands smooth).shortInterval

/-- For any prescribed positive q, the stated exponent suffices for every
higher power of two multiplying q. -/
theorem dyadic_multiples_of_prescribed_order {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) :
    ∃ C : ℕ, ∀ q : ℕ, 0<q → ∀ e : ℕ, C*3^logStar (q:ℝ) ≤ e →
      HadamardExists (2^e*q) :=
  (uniform_dyadic_orders_of_three_smooth_summands smooth).prescribed

end ButsonTowers.ShortIntervalBound
