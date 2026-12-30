module

public import Levels.EditBound
public import Levels.DistanceRepair

/-! The exact scores on and off the small corner. -/
@[expose] public section
namespace NearMiss.Levels
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall
variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)}

theorem hall_scores (h : PositiveHallDefect X R C) :
    Exists fun t : Int => And (Or (t = 1) (t = -1))
      (forall i c, score X i c = X i c * t *
        if And (Membership.mem R i) (Membership.mem C c) then (n:Int)-4 else 4) := by
  let w := Classical.choice (to_orrick h)
  have p (i : Small) : univ.sum (fun j => P j i) = 2 := by revert i; decide +kernel
  have prow (i : Small) : univ.sum (P i) = 2 := by revert i; decide +kernel
  have bal (j : Small) : (field w.rowField j).card = w.q := w.rows_balanced j
  have large (i : Small) : univ.sum (fun j => P i (w.rowField j)) = 2 * (w.q:Int) := by
    have hh := weighted_field_sum w.rowField (P i) (fun _ => 1)
    simp only [mul_one,sum_const,nsmul_eq_mul,bal,<- sum_mul] at hh
    rw [hh,prow]
  have big (i : Large w.q) : univ.sum (fun j => w.largeBlock j i) = 2 := by
    rw [<- sum_by_field w.rowField (fun j => w.largeBlock j i)]
    simp [w.field_sums.2]
  let er := w.rowLabels
  let ec := w.colLabels
  let Y := positive w.rowField w.colField w.largeBlock
  have packed (a b : Index w.q) :
      w.sign * (defect X * X) (er a) (ec b) =
        univ.sum fun j => defect X (er a) (er j) * Y j b := by
    rw [Matrix.mul_apply,<- er.sum_comp (fun j => defect X (er a) j * X j (ec b)),mul_sum]
    apply sum_congr rfl
    intro j _
    have hy : w.sign * X (er j) (ec b) = Y j b :=
      congrFun (congrFun w.positive_eq j) b
    rw [mul_left_comm,hy]
  have value (a b : Index w.q) :
      w.sign * (defect X * X) (er a) (ec b) =
        if And (Membership.mem R (er a)) (Membership.mem C (ec b)) then (n:Int)-4 else 4 := by
    have sr : Selects R er := w.selects_rows
    have sc : Selects C ec := w.selects_cols
    rw [packed,Fintype.sum_sum_type]
    cases a <;> cases b <;>
      simp [h.row_defect,sr.1,sr.2,sc.1,sc.2,Y,positive,block,<- mul_sum,p,large,big]
    have := w.order
    omega
  refine Exists.intro w.sign (And.intro w.sign_spec ?_)
  intro i c
  cases er.surjective i with | intro a ha =>
    cases ec.surjective c with | intro b hb =>
      rw [<- ha,<- hb,<- value,score]
      rcases w.sign_spec with e|e <;> rw [e] <;> ring

theorem hall_dots (h : PositiveHallDefect X R C) (j c : Fin n) :
    And (0 <= defect X.transpose j c) (|defect X.transpose j c| <= 2) := by
  rw [h.col_defect]
  split <;> decide

theorem edit_positive (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hd : d X H = (n:Int)-4) {i : Fin n} (hk : k X H i <= 2) :
    forall j, Ne (X i j) (H i j) -> 8 <= score X i j := by
  cases hall_scores h with | intro t ht =>
    have pos (j : Fin n) (hj : Ne (X i j) (H i j)) : X i j = t := by
      have h1 := edit_cost h.sign hh hj (fun l => (hall_dots h l j).2)
      rw [ht.2] at h1
      have := h.order_ge
      rcases h.sign i j with a|a <;> rcases ht.1 with b|b <;>
        rw [a,b] at h1 <;> split at h1 <;> omega
    intro j hj
    have hb := edit_bound h.sign hh hj
    have hu : X i j * (H * defect X.transpose) i j <= score X i j := by
      rw [score,intertwine,Matrix.mul_apply,Matrix.mul_apply,mul_sum,mul_sum]
      apply sum_le_sum
      intro l _
      by_cases he : X i l = H i l
      . rw [he]
      have := (hall_dots h l j).1
      rw [pos j hj,pos l he]
      rcases ht.1 with a|a <;> rcases hh.1 i l with b|b <;> rw [a,b] <;> omega
    omega

theorem large_cost (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hd : d X H = (n:Int)-4) {i : Fin n} (hi : Not (Membership.mem R i)) :
    Or (k X H i = 0) (3 <= k X H i) := by
  by_cases hk : 3 <= k X H i
  . exact Or.inr hk
  left
  have hz : changed X H i = EmptyCollection.emptyCollection := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hb := edit_positive h hh hd (by omega : k X H i <= 2) j (mem_filter.mp hj).2
    cases hall_scores h with | intro t ht =>
      rw [ht.2,ite_eq_right (by simp [hi])] at hb
      rcases h.sign i j with a|a <;> rcases ht.1 with b|b <;> rw [a,b] at hb <;> omega
  simp [k,hz]

end NearMiss.Levels
