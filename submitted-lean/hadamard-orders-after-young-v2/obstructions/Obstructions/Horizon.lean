import Obstructions.Prefix
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Obstructions
open scoped Classical

/-- Farrell, 2612.09452v1, Theorem 7.1. Use N = floor X for an infinite
word. For a finite word of length L extend arbitrarily beyond L and
use N = min L (floor X). No tested correlation uses the extension. -/
theorem prefix_bound_real {r : Nat} (y : Nat -> Vec r) (X : Real) (hX : 1 <= X)
    (N : Nat) (hN : (N : Real) <= X)
    (hy : forall t, t < N -> Finset.univ.sum (fun i => y t i ^ 2) = 1) :
    ((Finset.Icc 1 N).filter (ComplementaryPrefix y)).card <=
      3 * r * (1 + Nat.floor (Real.logb 2 X)) := by
  refine le_trans (prefix_bound y N hy) (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
  apply Nat.le_floor
  by_cases hz : N = 0
  . subst N
    simpa using Real.logb_nonneg (b := 2) (by norm_num) hX
  have hpos : 0 < (N : Real) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have h := Real.natLog_le_logb N 2
  push_cast at h
  exact le_trans h (Real.logb_le_logb_of_le (by norm_num) hpos hN)

end Obstructions
