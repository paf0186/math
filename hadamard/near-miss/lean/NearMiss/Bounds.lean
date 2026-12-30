module

public import NearMiss.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! Bounds in terms of the number of changes from a Hadamard matrix. -/

public section
namespace NearMiss

open Finset

variable {n : Nat} {X Y : Mat n} {i j : Fin n}

/-- A column changes the product of the two signs exactly when just
one of them changes. In that case the absolute change is two. -/
private theorem product_change (hX : IsSign X) (hY : IsSign Y) (i j c : Fin n) :
    |X i c * X j c - Y i c * Y j c| =
      if Membership.mem (symmDiff (changed X Y i) (changed X Y j)) c
      then 2 else 0 := by
  simp only [mem_symmDiff, changed, mem_filter, mem_univ, true_and]
  rcases hX i c with hi | hi <;> rcases hX j c with hj | hj <;>
    rcases hY i c with hi' | hi' <;> rcases hY j c with hj' | hj' <;>
    rw [hi, hj, hi', hj'] <;> decide

theorem abs_rowDot_le_symmDiff (hX : IsSign X) (hY : IsHadamard Y) (hij : Ne i j) :
    |rowDot X i j| <= 2 * ((symmDiff (changed X Y i) (changed X Y j)).card : Int) := by
  have hzero : rowDot Y i j = 0 := by rw [hY.rowDot_eq, ite_eq_right hij]
  calc
    |rowDot X i j| = |rowDot X i j - rowDot Y i j| := by rw [hzero, sub_zero]
    _ <= univ.sum (fun c => |X i c * X j c - Y i c * Y j c|) := by
      unfold rowDot
      rw [<- sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ = _ := by
      simp_rw [product_change hX hY.1]
      rw [sum_ite_mem_eq _ (fun _ => (2 : Int)), sum_const, nsmul_eq_mul, mul_comm]

theorem abs_rowDot_le (hX : IsSign X) (hY : IsHadamard Y) (hij : Ne i j) :
    |rowDot X i j| <= 2 * (k X Y i + k X Y j) := by
  apply (abs_rowDot_le_symmDiff hX hY hij).trans
  apply mul_le_mul_of_nonneg_left _ (by decide : (0 : Int) <= 2)
  unfold k
  rw [<- Nat.cast_add, Nat.cast_le]
  exact (card_le_card symmDiff_subset_union).trans (card_union_le _ _)

theorem offDiag_mono {f g : Fin n -> Fin n -> Int}
    (h : forall i j, Ne i j -> f i j <= g i j) : offDiag f <= offDiag g :=
  sum_le_sum fun i _ => sum_le_sum fun j hj => h i j (mem_erase.mp hj).1.symm

theorem offDiag_mul (a : Int) (f : Fin n -> Fin n -> Int) :
    offDiag (fun i j => a * f i j) = a * offDiag f := by
  simp only [offDiag, mul_sum]

/-- Each row occurs in each position of exactly n minus one ordered pairs. -/
theorem offDiag_add_rows (f : Fin n -> Int) :
    offDiag (fun i j => f i + f j) = 2 * ((n : Int) - 1) * univ.sum f := by
  rw [offDiag_eq]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    <- mul_sum]
  ring

theorem absSum_le (hX : IsSign X) (hY : IsHadamard Y) :
    absSum X <= 4 * ((n : Int) - 1) * d X Y := by
  calc
    absSum X <= offDiag (fun i j => 2 * (k X Y i + k X Y j)) :=
      offDiag_mono fun _ _ hij => abs_rowDot_le hX hY hij
    _ = _ := by
      rw [offDiag_mul 2 (fun i j => k X Y i + k X Y j), offDiag_add_rows]
      unfold d
      ring

theorem k_add_k_le_d (X Y : Mat n) (hij : Ne i j) : k X Y i + k X Y j <= d X Y := by
  rw [<- sum_pair (f := k X Y) hij]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => k_nonneg X Y a

/-- Each absolute dot product is at most twice d. Use this once in the
square, then sum the other factor using the ordered pair bound. -/
theorem E_le (hX : IsSign X) (hY : IsHadamard Y) :
    E X <= 8 * ((n : Int) - 1) * d X Y ^ 2 := by
  have h2d : 0 <= 2 * d X Y := mul_nonneg (by decide) (d_nonneg X Y)
  calc
    E X <= offDiag (fun i j => 2 * d X Y * |rowDot X i j|) := by
      apply offDiag_mono
      intro i j hij
      have h : |rowDot X i j| <= 2 * d X Y :=
        (abs_rowDot_le hX hY hij).trans
          (mul_le_mul_of_nonneg_left (k_add_k_le_d X Y hij) (by decide))
      rw [<- sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = 2 * d X Y * absSum X := offDiag_mul _ (fun i j => |rowDot X i j|)
    _ <= 2 * d X Y * (4 * ((n : Int) - 1) * d X Y) :=
      mul_le_mul_of_nonneg_left (absSum_le hX hY) h2d
    _ = _ := by ring

theorem gramError_le (hX : IsSign X) (hY : IsHadamard Y) :
    gramError X <= 8 * ((n : Int) - 1) * d X Y ^ 2 := by
  rw [<- E_eq_gramError hX]
  exact E_le hX hY

end NearMiss
