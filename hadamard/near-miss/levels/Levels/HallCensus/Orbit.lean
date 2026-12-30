module

public import Levels.HallCensus.Orientations
import Mathlib.Tactic

/-! The orientation test retains exactly one permutation class. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Orientations
open _root_.Levels _root_.Levels.DistanceExamples Cutoff

abbrev Perm := Equiv.Perm I

theorem swap_ok (u : Nat) (i : I) :
    And (swap u (swap u i) = i) (Iff ((swap u i).val < 4) (i.val < 4)) := by
  fin_cases i <;> norm_num [swap,group] <;> split <;> simp_all

def perm (u : Nat) : Perm :=
  Equiv.mk (swap u) (swap u) (fun i => (swap_ok u i).1) (fun i => (swap_ok u i).1)

theorem same_class {w : Nat} (h : Membership.mem codes w) :
    Exists fun u => form w = X12.submatrix (perm u) (perm (u >>> 4)) := by
  cases List.mem_map.mp h with | intro p hp =>
  cases p with | mk x u =>
    have e : x = w := hp.2
    subst x
    have a := List.all_eq_true.mp table_ok _ hp.1
    change agrees w u = true at a
    unfold agrees at a
    have check := of_decide_eq_true a
    exact Exists.intro u (Matrix.ext check)

private theorem preserves (X : M) (u v : Nat)
    (h : forall i j : I, defect X i j =
      if Iff (Membership.mem (cut 12) i) (Membership.mem (cut 12) j) then 0 else 2)
    (i j : I) : defect (X.submatrix (perm u) (perm v)) i j =
      if Iff (Membership.mem (cut 12) i) (Membership.mem (cut 12) j) then 0 else 2 := by
  have e : defect (X.submatrix (perm u) (perm v)) i j = defect X (perm u i) (perm u j) := by
    simp only [defect,Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,Matrix.sub_apply,
      Matrix.submatrix_apply,Matrix.smul_apply,Matrix.one_apply,(perm u).injective.eq_iff]
  rw [e,h]
  have eq (l) : Iff ((perm u l).val < 4) (l.val < 4) := (swap_ok u l).2
  simp [cut,eq]

theorem retained {w : Nat} (h : Membership.mem codes w) :
    PositiveHallDefect (form w) (cut 12) (cut 12) := by
  cases same_class h with | intro u a =>
    rw [a]
    refine PositiveHallDefect.mk (fun i j => defect12.sign _ _) defect12.order_ge
      defect12.order_mod defect12.row_card defect12.col_card
      (preserves _ _ _ defect12.row_defect) ?_
    rw [Matrix.transpose_submatrix]
    exact preserves _ _ _ defect12.col_defect

theorem necessary {w : Nat} (h : PositiveHallDefect (form w) (cut 12) (cut 12)) :
    test w = true := by
  have e (i j : I) (hi : 4 <= i.val) (hj : 4 <= j.val) (hn : Ne i j) :
      rowDot (form w) i j = 0 := by
    have a := h.row_defect i j
    simpa [defect_eq,cut,hn,not_lt.mpr hi,not_lt.mpr hj] using a
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  repeat' first | apply And.intro | exact e _ _ (by decide) (by decide) (by decide)

theorem classification (w : Nat) :
    Iff (And (w < 4096) (PositiveHallDefect (form w) (cut 12) (cut 12)))
      (Membership.mem codes w) := by
  constructor
  . intro h
    rw [<- exhaust]
    exact List.mem_filter.mpr (And.intro (List.mem_range.mpr h.1) (necessary h.2))
  intro h
  refine And.intro ?_ (retained h)
  rw [<- exhaust] at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

def readCode (X : M) : Nat :=
  ((List.range 12).map fun k =>
    let a := k/3
    let b := if k%3 < a then k%3 else k%3+1
    if X (Fin.ofNat 12 (4+2*a)) (Fin.ofNat 12 (5+2*b)) = -1 then 2^k else 0).sum

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem distinct_codes : codes.all (fun w => readCode (form w) == w) = true := by decide +kernel

theorem distinct_forms :
    And ((codes.map form).length = 128) (codes.map form).Nodup := by
  refine And.intro (by rw [List.length_map,count.1]) ?_
  apply List.Nodup.map_on _ count.2
  intro x hx y hy he
  have a : readCode (form x) = x := beq_iff_eq.mp (List.all_eq_true.mp distinct_codes x hx)
  have b : readCode (form y) = y := beq_iff_eq.mp (List.all_eq_true.mp distinct_codes y hy)
  rw [he] at a
  exact a.symm.trans b

end NearMiss.Levels.HallCensus.Orientations
