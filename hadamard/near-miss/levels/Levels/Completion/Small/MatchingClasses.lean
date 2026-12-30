module

public import Levels.Completion.Small.OneClass

/-! One signed equivalence class of matching inputs at each smaller order. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Orbit
open Prefix

variable {q n : Nat} {X : Mat n} {y : Pair q}

def UniqueClass (y : Pair q) : Prop :=
  And (And (IsSign (y.square (standard q) (standard q)))
    (And (Perfect (y.square (standard q) (standard q)))
      (Perfect (y.square (standard q) (standard q)).transpose)))
    (forall X : Mat (4*q), IsSign X -> Perfect X -> Perfect X.transpose -> Form X y)

theorem single (hq : 2 <= q) (h : forall X : Mat (4*q), Covers X y #[#[]]) :
    UniqueClass y := by
  refine And.intro (y.both_perfect _ _) ?_
  intro X hx hr hc
  cases normalize hx hr hc rfl hq with | intro z =>
    exact h X #[] (by simp) z.p (by intro i j hi; simp at hi) (normal z)

/- At eight the unused columns are equivalent. For each possible new
row, swap its nonzero column into the first unused position. -/
def edge0 : List (Prod Shape (List Edge)) := [(#[], [
  Edge.mk 1 0 12816 12816 12816 12816,
  Edge.mk 2 0 12816 12816 12801 12801,
  Edge.mk 4 0 12816 12816 12306 12306,
  Edge.mk 8 0 12816 12816 531 531])]
theorem check0 : check 2 #[#[1]] edge0 = true := by decide +kernel

def edge1 : List (Prod Shape (List Edge)) := [(#[1], [
  Edge.mk 2 0 12816 12816 12816 12816,
  Edge.mk 4 0 12816 12816 12576 12576,
  Edge.mk 8 0 12816 12816 4656 4656])]
theorem check1 : check 2 #[#[1, 2]] edge1 = true := by decide +kernel

def edge2 : List (Prod Shape (List Edge)) := [(#[1, 2], [
  Edge.mk 4 0 12816 12816 12816 12816,
  Edge.mk 8 0 12816 12816 8976 8976])]
theorem check2 : check 2 #[#[1, 2, 4]] edge2 = true := by decide +kernel

def edge3 : List (Prod Shape (List Edge)) := [(#[1, 2, 4], [
  Edge.mk 8 0 12816 12816 12816 12816])]
theorem check3 : check 2 #[#[1, 2, 4, 8]] edge3 = true := by decide +kernel

theorem one8 : UniqueClass rep8 := by
  apply single (by decide)
  intro X
  apply stage (inputs := edge0) rfl check0
  apply stage (inputs := edge1) rfl check1
  apply stage (inputs := edge2) rfl check2
  apply stage (inputs := edge3) rfl check3
  exact orbit8

theorem one12 : UniqueClass rep12 := by
  apply single (by decide)
  intro X
  apply stage stage3x0_rows stage3x0_ok
  apply stage stage3x1_rows stage3x1_ok
  apply stage stage3x2_rows stage3x2_ok
  apply stage stage3x3_rows stage3x3_ok
  apply stage stage3x4_rows stage3x4_ok
  apply stage stage3x5_rows stage3x5_ok
  exact orbit12

theorem one16 : UniqueClass rep16 := by
  apply single (by decide)
  intro X
  apply stage stage4x0_rows stage4x0_ok
  apply stage stage4x1_rows stage4x1_ok
  apply stage stage4x2_rows stage4x2_ok
  apply stage stage4x3_rows stage4x3_ok
  apply stage stage4x4_rows stage4x4_ok
  apply stage stage4x5_rows stage4x5_ok
  apply stage stage4x6_rows stage4x6_ok
  apply stage stage4x7_rows stage4x7_ok
  exact orbit16

end NearMiss.Levels.Completion.Small.Orbit
