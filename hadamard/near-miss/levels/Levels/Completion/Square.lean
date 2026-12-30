module

public import Levels.Completion.Choice
import Mathlib.Tactic.Ring

/-! Expand an arbitrary pair, with prescribed row and column labels. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset Cutoff
variable {q n : Nat}

abbrev Labels (q n : Nat) := Equiv (Both q) (Fin n)

def mate : Both q -> Both q := Sum.elim Sum.inr Sum.inl

theorem mate_ne (i : Both q) : Ne i (mate i) := by cases i <;> simp [mate]

def Realizes (X : Mat n) (r : Labels q n) : Prop :=
  forall i j, defect X (r i) (r j) = if mate i = j then 4 else 0

theorem Realizes.perfect {X : Mat n} {r : Labels q n} (h : Realizes X r) : Perfect X := by
  intro t
  let i := r.symm t
  rw [<- r.apply_symm_apply t]
  refine Exists.intro (r (mate i)) (And.intro (r.injective.ne (mate_ne i))
    (And.intro ?_ ?_))
  . rw [h,ite_eq_left rfl]
    decide
  intro k hk
  rw [<- r.apply_symm_apply k,h,ite_eq_right]
  intro h
  apply hk
  rw [h,r.apply_symm_apply]

def Kept (X H : Mat n) : Prop :=
  forall i j, Ne i j -> Ne (rowDot X i j) 0 -> Or (H i = X i) (H j = X j)

def Extends (X : Mat n) := Exists fun H => And (IsHadamard H) (Kept X H)

def label (r c : Labels q n) (f : Both q -> Word q) : Mat n :=
  Matrix.of fun i j => f (r.symm i) (c.symm j)

theorem label_apply (r c : Labels q n) (f : Both q -> Word q) (i j : Both q) :
    label r c f (r i) (c j) = f i j := by simp [label]

theorem dot_label (X : Mat n) (c : Labels q n) (i j : Fin n) :
    rowDot X i j = dotProduct (fun k => X i (c k)) (fun k => X j (c k)) :=
  (c.sum_comp fun k => X i k * X j k).symm

theorem label_dot (r c : Labels q n) (f : Both q -> Word q) (i j : Both q) :
    rowDot (label r c f) (r i) (r j) = dotProduct (f i) (f j) := by
  rw [dot_label _ c]
  simp only [label_apply]

theorem label_size (r : Labels q n) : n = 4*q := by
  have h := Fintype.card_congr r
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at h
  omega

noncomputable def standard (q : Nat) : Labels q (4*q) :=
  Fintype.equivOfCardEq (by simp [Both,Idx]; omega)

namespace Pair
variable (p : Pair q)

def rows : Both q -> Word q := Sum.elim p.keep (fun i => join (p.V i) (-p.U i))

def square (r c : Labels q n) : Mat n := label r c p.rows

theorem square_sign (r c : Labels q n) : IsSign (p.square r c) := by
  intro i j
  change Sign (p.rows (r.symm i) (c.symm j))
  cases r.symm i with
  | inl k => exact p.signs k _
  | inr k => exact swap_signs (p.signs k) _

def dual : Pair q where
  order := p.order
  U := p.U.transpose
  V := p.V.transpose
  low := p.low.dual (ne_of_gt p.apos)
  high := p.high.dual (by unfold b; omega)
  signs := by
    intro i
    rintro (j|j)
    . exact p.signs j (.inl i)
    exact p.signs j (.inr i)

theorem transpose_square (r c : Labels q n) :
    (p.square r c).transpose = p.dual.square c r := by
  ext i j
  change p.rows (r.symm j) (c.symm i) = p.dual.rows (c.symm i) (r.symm j)
  cases r.symm j <;> cases c.symm i <;>
    simp [rows,keep,join,dual,sub_eq_add_neg]

theorem row_formula (i j : Both q) :
    dotProduct (p.rows i) (p.rows j) =
      (if i=j then 4*(q:Int) else 0) + (if mate i=j then 4 else 0) := by
  cases i <;> cases j <;>
    simp only [rows,keep,mate,Sum.elim_inl,Sum.elim_inr,join_dot,neg_dotProduct,
      dotProduct_neg,gram_dot.mp p.low,gram_dot.mp p.high,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,ite_false] <;>
    unfold a b <;> split <;> ring

theorem square_realizes (r c : Labels q n) : Realizes (p.square r c) r := by
  intro i j
  have h : (n:Int) = 4*(q:Int) := by have := label_size r; omega
  rw [defect_eq,square,label_dot,p.row_formula,h]
  simp only [Equiv.apply_eq_iff_eq]
  omega

theorem both_perfect (r c : Labels q n) :
    And (IsSign (p.square r c)) (And (Perfect (p.square r c))
      (Perfect (p.square r c).transpose)) := by
  rw [p.transpose_square]
  exact And.intro (p.square_sign r c) (And.intro (p.square_realizes r c).perfect
    (p.dual.square_realizes c r).perfect)

end Pair
end NearMiss.Levels.Completion
