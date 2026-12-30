module

public import Levels.HallCensus.Fields
import Mathlib.Tactic

/-! Every order twelve positive Hall input is a relabelling of the
displayed representative, up to a global sign. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Orientations
open _root_.Levels _root_.Levels.Hall _root_.Levels.DistanceExamples Cutoff

variable {X : M} {R C : Finset I}

private theorem arises {w : Nat} (lt : w < 4096) (h : PositiveHallDefect X R C)
    (r c : Perm) (s : Int) (hs : Or (s = 1) (s = -1))
    (eq : (HSMul.hSMul s X).submatrix r c = form w)
    (large : forall i : I, 4 <= i.val -> Not (Membership.mem R (r i))) :
    Membership.mem codes w := by
  have orth (i j : I) (hi : 4 <= i.val) (hj : 4 <= j.val) (ne : Ne i j) :
      rowDot (form w) i j = 0 := by
    have hz := h.row_defect (r i) (r j)
    rw [defect_eq,ite_eq_right (r.injective.ne ne),sub_zero,
      ite_eq_left (iff_of_false (large i hi) (large j hj))] at hz
    rw [<- eq]
    unfold rowDot
    have re := Equiv.sum_comp c (fun k => X (r i) k * X (r j) k)
    rcases hs with a|a <;> simpa [a,Matrix.smul_apply] using re.trans hz
  rw [<- exhaust]
  refine List.mem_filter.mpr (And.intro (List.mem_range.mpr lt) ?_)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  repeat' first | apply And.intro | exact orth _ _ (by decide) (by decide) (by decide)

theorem one_orbit (h : PositiveHallDefect X R C) :
    Exists fun rows : Perm => Exists fun cols : Perm => Exists fun s : Int =>
      And (Or (s = 1) (s = -1)) (forall i j, s * X (rows i) (cols j) = X12 i j) := by
  cases to_orrick h with | intro w =>
  cases w with
  | mk q er ec s f g D hmin heven hn hr hc hs br bc sums had he =>
    have eq : q = 2 := by omega
    subst q
    cases order_exists br with | intro r =>
    cases order_exists bc with | intro c =>
    have hd : _root_.Levels.Hall.Signs D := fun i j => by
      simpa [orrick,block] using had.1 (er (.inr i)) (ec (.inr j))
    let a := r.labels.trans er
    let b := c.labels.trans ec
    have e : (HSMul.hSMul s X).submatrix a b = form (pattern D r c) := by
      rw [<- field_form r c hd sums,<- he]
      rfl
    have l (i : I) (hi : 4 <= i.val) : Not (Membership.mem R (a i)) := by
      change Not (Membership.mem R (er (r.atIndex i)))
      rw [Order.atIndex,ite_eq_right (not_lt.mpr hi)]
      exact hr.2 _
    have valid := arises (Completion.Pattern.point_lt _ _) h a b s hs e l
    cases same_class valid with | intro u hu =>
      rw [hu] at e
      refine Exists.intro ((perm u).symm.trans a)
        (Exists.intro ((perm (u >>> 4)).symm.trans b) (Exists.intro s (And.intro hs ?_)))
      intro i j
      have ee := congrFun (congrFun e ((perm u).symm i)) ((perm (u >>> 4)).symm j)
      simpa only [Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
        Equiv.apply_symm_apply,Equiv.trans_apply] using ee

end NearMiss.Levels.HallCensus.Orientations
