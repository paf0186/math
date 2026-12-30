module

public import Levels.HallDefect
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Rank over the reals of the two defects on a positive Hall cut. -/
@[expose] public section
namespace NearMiss.Levels
open Cutoff Finset _root_.Levels

variable {n : Nat} {X : Mat n} {R C : Finset (Fin n)}

def realDefect (X : Mat n) : Matrix (Fin n) (Fin n) Real :=
  Matrix.of fun i j => ((defect X i j : Int) : Real)

theorem cut_rank (h : forall i j, defect X i j =
    if Iff (Membership.mem R i) (Membership.mem R j) then 0 else 2)
    (h0 : 0 < R.card) (h1 : R.card < n) : (realDefect X).rank = 2 := by
  apply le_antisymm
  . let A : Matrix (Fin n) (Fin 2) Real := Matrix.of fun i k =>
      if Iff (Membership.mem R i) (k = 0) then 1 else 0
    let B : Matrix (Fin 2) (Fin n) Real := Matrix.of fun k j =>
      if Iff (Membership.mem R j) (k = 0) then 0 else 2
    have e : realDefect X = A * B := by
      ext i j
      by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j <;>
        simp [realDefect,h,Matrix.mul_apply,Fin.sum_univ_two,A,B,hi,hj]
    rw [e]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using A.rank_le_card_width)
  cases card_pos.mp h0 with | intro i hi =>
  have h2 : 0 < (compl R).card := by simp [card_compl,h1]
  cases card_pos.mp h2 with | intro j hj =>
  have hj' := mem_compl.mp hj
  let r : Fin 2 -> Fin n := fun k => if k = 0 then i else j
  let c : Fin 2 -> Fin n := fun k => if k = 0 then j else i
  have e : (realDefect X).submatrix r c =
      HSMul.hSMul (2 : Real) (1 : Matrix (Fin 2) (Fin 2) Real) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [r,c,realDefect,h,hi,hj',Matrix.smul_apply]
  have b := (realDefect X).rank_submatrix_le_of_finite_width r c
  have hne : Membership.mem (nonZeroDivisors Real) (2:Real) :=
    mem_nonZeroDivisors_of_ne_zero (by norm_num)
  rw [e,Matrix.rank_smul_of_mem_nonZeroDivisors _ hne,Matrix.rank_one,Fintype.card_fin] at b
  exact b

theorem hall_rank (h : PositiveHallDefect X R C) :
    And ((realDefect X).rank = 2) ((realDefect X.transpose).rank = 2) := by
  have := h.order_ge
  exact And.intro (cut_rank h.row_defect (by rw [h.row_card]; decide) (by rw [h.row_card]; omega))
    (cut_rank h.col_defect (by rw [h.col_card]; decide) (by rw [h.col_card]; omega))

end NearMiss.Levels
