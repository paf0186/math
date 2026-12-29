module

public import TwoPair.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int

/-! Each column contributes at most one to the absolute weight of a channel pair. -/

public section

namespace TwoPair

private theorem coeff_bound {d : Cell} (hd : d.Valid) (p : Fin 8) : |d.coeff p| ≤ 1 := by
  unfold Cell.coeff
  split
  · rcases hd.2.1 with h | h <;> simp [h]
  · split
    · rcases hd.2.2 with h | h <;> simp [h]
    · simp

/-- In any valid table the absolute weight is at most the number of columns. -/
theorem weight_bound {n : ℕ} {T : Table n} (hv : ∀ i j, (T i j).Valid)
    (i k : Fin n) (p q : Fin 8) (same : Bool) :
    |weight T i k p q same| ≤ (n : ℤ) := by
  unfold weight
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      split
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (coeff_bound (hv i j) p)).trans
          (coeff_bound (hv k j) q)
      · simp
    _ = _ := by simp

end TwoPair
