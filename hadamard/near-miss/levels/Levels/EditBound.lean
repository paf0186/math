module

public import Levels.Adjacent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! A necessary condition at each position of an arbitrary repair. -/
@[expose] public section
namespace NearMiss.Levels
open Cutoff Finset
variable {n : Nat} {X H : Mat n} {i c : Fin n}

theorem edit_identity (X : Mat n) (hh : IsHadamard H) :
    H * defect X.transpose = HSMul.hSMul (n:Int) (X - H) + H * (X-H).transpose * X := by
  rw [defect,Matrix.transpose_transpose,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,Matrix.transpose_sub,Matrix.mul_sub,Matrix.sub_mul,hh.2,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,smul_sub]
  abel

theorem edit_bound (hx : IsSign X) (hh : IsHadamard H) (h : Ne (X i c) (H i c)) :
    2 * ((n:Int) - d X H) <= X i c * (H * defect X.transpose) i c := by
  have ht : -(2 * d X H) <= X i c * (H * (X-H).transpose * X) i c := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,sum_mul,mul_sum,d_sum,
      <- sum_neg_distrib]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro e _
    by_cases he : X j e = H j e
    . simp [he]
    rw [ite_eq_left he]
    rcases hx i c with a|a <;> rcases hh.1 i e with b|b <;> rcases hx j c with t|t <;>
      rcases hx j e with f|f <;> rcases hh.1 j e with g|g <;> rw [a,b,t,f,g] <;> decide
  have hs : X i c * (((n:Int) * (X i c-H i c))) = 2 * (n:Int) := by
    rcases hx i c with a|a <;> rcases hh.1 i c with b|b <;>
      rw [a,b] at h <;> first | contradiction | rw [a,b]; ring
  rw [edit_identity X hh,Matrix.add_apply, Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    mul_add,hs]
  omega

theorem same_side_bound (hx : IsSign X) (hh : IsHadamard H)
    (h : Ne (X i c) (H i c))
    (hs : forall j, Ne (X i j) (H i j) -> defect X.transpose j c = 0) :
    2 * ((n:Int)-d X H) <= score X i c := by
  have ht := edit_bound hx hh h
  have e : (H * defect X.transpose) i c = (X * defect X.transpose) i c := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    by_cases hj : X i j = H i j
    . rw [hj]
    rw [hs j hj,mul_zero,mul_zero]
  rw [e,<- intertwine] at ht
  exact ht

theorem edit_cost (hx : IsSign X) (hh : IsHadamard H)
    (h : Ne (X i c) (H i c)) (hb : forall j, |defect X.transpose j c| <= 2) :
    2 * ((n:Int)-d X H) <= score X i c + 4*k X H i := by
  have ht := edit_bound hx hh h
  have hsum : X i c * (H * defect X.transpose) i c - score X i c <= 4*k X H i := by
    rw [score,intertwine,Matrix.mul_apply,Matrix.mul_apply]
    have hk : k X H i = univ.sum (fun j => if Ne (X i j) (H i j) then (1:Int) else 0) :=
      (sum_boole _ _).symm
    rw [hk,mul_sum,mul_sum,mul_sum,<- sum_sub_distrib]
    apply sum_le_sum
    intro j _
    by_cases he : X i j = H i j
    . simp [he]
    rw [ite_eq_left he]
    have := abs_le.mp (hb j)
    rcases hx i c with a|a <;> rcases hx i j with b|b <;> rcases hh.1 i j with e|e <;>
      rw [a,b,e] <;> omega
  omega

theorem one_edit_bound (hx : IsSign X) (hh : IsHadamard H) (hi : k X H i = 1) :
    Exists fun c => 2 * ((n:Int)-d X H) <= score X i c := by
  have hc : (changed X H i).card = 1 := by unfold k at hi; omega
  cases card_eq_one.mp hc with | intro c he =>
    have hz (j : Fin n) : Iff (Ne (X i j) (H i j)) (j = c) := by
      have h := congrArg (fun T : Finset (Fin n) => Membership.mem T j) he
      simpa [changed] using Iff.of_eq h
    refine Exists.intro c (same_side_bound hx hh ((hz c).mpr rfl) ?_)
    intro j hj
    rw [(hz j).mp hj,defect_self hx.transpose]

end NearMiss.Levels
