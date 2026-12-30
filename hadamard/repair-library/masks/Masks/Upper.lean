import Masks.Universal
import Masks.Embed

/-! Conversion of the large-order packing theorem into bounds for all powers of two. -/

namespace Masks
open Finset
noncomputable section

theorem all_order_packing {B : Real} {N : Nat} (hb : 0 < B)
    (hp : forall n : Nat, N <= n -> PowTwo n -> forall M : Mask n,
      B * (n : Real)^2 / (Real.log n)^2 < M.card -> Packed M) :
    exists C : Real, 0 < C /\ forall n : Nat, 2 <= n -> PowTwo n ->
      forall M : Mask n, C * (n : Real)^2 / (Real.log n)^2 < M.card -> Packed M := by
  refine Exists.intro (B + (N : Real)^2) (And.intro (by positivity) ?_)
  intro n hn ht M h
  by_cases hN : N <= n
  . apply hp n hN ht M
    apply lt_of_le_of_lt _ h
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
  . have hn' : (1 : Real) < n := by exact_mod_cast (show 1 < n by omega)
    have hl := Real.log_pos hn'
    have hlt : (n : Real) < N := by exact_mod_cast (lt_of_not_ge hN)
    have ha : (Real.log n)^2 <= B + (N : Real)^2 := by
      have hle := (Real.log_le_self (by linarith : (0 : Real) <= n)).trans hlt.le
      nlinarith
    have hmax : (M.card : Real) <= (n : Real)^2 := by
      exact_mod_cast (show M.card <= n^2 by simpa [Cell, sq] using M.card_le_univ)
    have he : (n : Real)^2 <= (B + (N : Real)^2) * n^2 / Real.log n ^ 2 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (n : Real))]
    exact (not_lt.mpr (hmax.trans he) h).elim

theorem upper_of_packing {C : Real}
    (hp : forall n : Nat, 2 <= n -> PowTwo n -> forall M : Mask n,
      C * (n : Real)^2 / (Real.log n)^2 < M.card -> Packed M)
    (n : Nat) (hn : 2 <= n) (ht : PowTwo n) :
    (Umin n : Real) <= C * n^2 / (Real.log n)^2 := by
  cases Umin_attained n
  rename_i M hM
  rw [hM.2]
  exact le_of_not_gt fun h => packed_not_minSafe (hp n hn ht M h) hM.1

end
end Masks
