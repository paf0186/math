module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Algebra.GroupWithZero.Divisibility

/-!
# Recovering bounded integer coefficients

The certificate packs an 8 by 8 table into a single integer. A signed digit
strictly between −256 and 256 vanishes if it is divisible by 256.
-/

public section

namespace TwoPair

/-- A zero packed sum with small signed coefficients has only zero digits. -/
theorem digits_injective (f : Fin 8 → Fin 8 → ℤ) (hf : ∀ p q, |f p q| < 256)
    (h : (∑ p, ∑ q, f p q * 256 ^ (8*p.val+q.val)) = 0) :
    ∀ p q, f p q = 0 := by
  have zeroBelow (k : ℕ) : ∀ p q : Fin 8, 8*p.val+q.val < k → f p q = 0 := by
    induction k with
    | zero => intro p q hlt; omega
    | succ k ih =>
      intro p q hlt
      by_cases hprev : 8*p.val+q.val < k
      · exact ih p q hprev
      have heq : 8*p.val+q.val = k := by omega
      -- Subtract the digit at k. Every remaining term is divisible by the next power.
      have hd : (256 : ℤ) ^ (k+1) ∣
          ∑ i : Fin 8, ∑ j : Fin 8,
            (f i j * 256 ^ (8*i.val+j.val) -
              if i = p then (if j = q then f p q * 256 ^ k else 0) else 0) := by
        apply Finset.dvd_sum
        intro i _
        apply Finset.dvd_sum
        intro j _
        by_cases ht : 8*i.val+j.val = k
        · have hi : i = p := by omega
          have hj : j = q := by omega
          subst i j
          simp [heq]
        have hx : (if i = p then (if j = q then f p q * (256 : ℤ) ^ k else 0)
            else 0) = 0 := by
          split_ifs <;> first | rfl | omega
        rw [hx, sub_zero]
        by_cases hsmall : 8*i.val+j.val < k
        · rw [ih i j hsmall, zero_mul]
          exact dvd_zero _
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
      simp [Finset.sum_sub_distrib, h] at hd
      rw [pow_succ', mul_dvd_mul_iff_right (pow_ne_zero k (by decide : (256 : ℤ) ≠ 0))] at hd
      have hb := abs_lt.mp (hf p q)
      omega
  exact fun p q => zeroBelow 64 p q (by omega)

end TwoPair
