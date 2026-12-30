module

public import Levels.Twenty.Row

/-! A singleton edit on a small row and two edits on a large row
both prescribe signs on every unchanged large row. -/
@[expose] public section
namespace NearMiss.Levels.Twenty
open Finset Cutoff Tight _root_.Levels

variable {X H : Mat 20} {R C : Finset (Fin 20)} {i c b : Fin 20}

theorem over_large (g : Fin 20 -> Int) (X H : Mat 20) (R : Finset (Fin 20)) :
    (moved X H R).sum g + (fixed X H R).sum g = (compl R).sum g := by
  rw [add_comm]
  unfold fixed moved
  rw [sum_filter_add_sum_filter_not]

theorem Candidate.singleton (f : Candidate X H R C)
    (hr : (moved X H R).card <= 6) (hi : Membership.mem R i) (hk : k X H i = 1) :
    And (4 <= (moved X H R).card) (partSum H C i = 0) := by
  cases card_eq_one.mp (show (changed X H i).card = 1 by unfold k at hk; omega)
  rename_i c hc
  have eq (l) (hl : Membership.mem (fixed X H R) l) : X l c = X i c := by
    have h := mem_filter.mp hl
    have e := singleton_dot f.hall f.target hi hc (mem_compl.mp h.1) h.2
    rcases f.hall.sign i c with a|a <;> rw [a] at e <;> omega
  have s := over_large (fun l => X l c) X H R
  rw [sum_congr (show fixed X H R = fixed X H R from rfl) eq,sum_const,nsmul_eq_mul] at s
  have t : ((compl R).sum fun l => X l c) = if Membership.mem C c then 8 else 2 :=
    f.transpose.long c
  rw [t] at s
  have h := part_bounds f.hall.sign.transpose (moved X H R) c
  change And (-((moved X H R).card:Int) <= (moved X H R).sum (fun l => X l c))
    ((moved X H R).sum (fun l => X l c) <= (moved X H R).card) at h
  have hn := f.fixed_card
  have key : And (4 <= (moved X H R).card) (And (Membership.mem C c) (X i c = 1)) := by
    rcases f.hall.sign i c with a|a <;> rw [a] at s <;> split at s <;> try omega
    exact And.intro (by omega) (And.intro (by assumption) (by assumption))
  have same (j) (hj : Membership.mem C j) (he : Ne (X i j) (H i j)) : X i j = 1 := by
    have m : Membership.mem (changed X H i) j := mem_filter.mpr (And.intro (mem_univ _) he)
    rw [hc,mem_singleton] at m
    rw [m,key.2.2]
  have he : Ne (X i c) (H i c) := (mem_filter.mp
    (show Membership.mem (changed X H i) c by rw [hc]; simp)).2
  have a := portion_pos X H key.2.1 he
  have b := portion_split X H C i
  have d := portion_nn X H (compl C) i
  refine And.intro key.1 ?_
  rw [sum_change f.hall.sign f.target same,f.short]
  omega

theorem Candidate.double_dot (f : Candidate X H R C)
    (hi : Membership.mem (moved X H R) i) (hne : Ne c b)
    (he : changed X H i = {c,b}) {l} (hl : Membership.mem (fixed X H R) l) :
    X i c * X l c + X i b * X l b = 0 := by
  have ia := mem_filter.mp hi
  have la := mem_filter.mp hl
  have il : Ne i l := by rintro rfl; exact ia.2 la.2
  have e := f.hall.row_defect i l
  rw [defect_eq,ite_eq_right il,sub_zero,
    ite_eq_left (iff_of_false (mem_compl.mp ia.1) (mem_compl.mp la.1))] at e
  have diff (j) : X i j * X l j - H i j * H l j =
      if Membership.mem (changed X H i) j then 2*(X i j * X l j) else 0 := by
    rw [<- clean la.2]
    simp only [changed,mem_filter,mem_univ,true_and]
    rcases f.hall.sign i j with a|a <;> rcases f.target.1 i j with d|d <;>
      rw [a,d] <;> norm_num <;> ring
  have z : rowDot X i l - rowDot H i l = 0 := by rw [e,f.target.rowDot_eq,ite_eq_right il]; rfl
  unfold rowDot at z
  rw [<- sum_sub_distrib,sum_congr rfl (fun j _ => diff j),<- sum_filter,
    filter_mem_eq_inter,univ_inter,he,sum_pair hne] at z
  omega

theorem Candidate.double (f : Candidate X H R C) (hr : (moved X H R).card <= 6)
    (hi : Membership.mem (moved X H R) i) (hk : k X H i = 2) :
    And ((moved X H R).card = 6) (partSum H C i = 2) := by
  cases card_eq_two.mp (show (changed X H i).card = 2 by unfold k at hk; omega)
  rename_i c he
  cases he
  rename_i b he
  obtain hne := he.1
  let g (l : Fin 20) := X l c * X l b
  have e := f.hall.col_defect c b
  rw [defect_eq,ite_eq_right hne,sub_zero] at e
  change univ.sum g = _ at e
  rw [<- sum_parts g X H R] at e
  have ub (S : Finset (Fin 20)) : S.sum g <= S.card := by
    have t : S.sum g <= S.sum (fun _ => (1:Int)) := by
      apply sum_le_sum
      intro l _
      rcases f.hall.sign l c with a|a <;> rcases f.hall.sign l b with d|d <;> rw [a,d] <;> decide
    simpa using t
  have lb : 0 <= R.sum g := by
    have t : (R.sum fun l => X l c + X l b - 1) <= R.sum g := by
      apply sum_le_sum
      intro l _
      rcases f.hall.sign l c with a|a <;> rcases f.hall.sign l b with d|d <;> rw [a,d] <;> decide
    have a : (R.sum fun l => X l c) = 2 := f.transpose.short c
    have d : (R.sum fun l => X l b) = 2 := f.transpose.short b
    rw [sum_sub_distrib,sum_add_distrib,a,d,sum_const,nsmul_eq_mul,f.hall.row_card] at t
    omega
  have ml : -((moved X H R).card:Int) <= (moved X H R).sum g := by
    have t : ((moved X H R).sum fun _ => (-1:Int)) <= (moved X H R).sum g := by
      apply sum_le_sum
      intro l _
      rcases f.hall.sign l c with a|a <;> rcases f.hall.sign l b with d|d <;> rw [a,d] <;> decide
    simpa using t
  have fixed_dot (l) (hl : Membership.mem (fixed X H R) l) : g l = -(X i c * X i b) := by
    have t := f.double_dot hi hne he.2 hl
    unfold g
    rcases f.hall.sign i c with a|a <;> rcases f.hall.sign i b with d|d <;>
      rcases f.hall.sign l c with x|x <;> rcases f.hall.sign l b with y|y <;>
      rw [a,d,x,y] at t <;> rw [a,d,x,y] <;> first | rfl | contradiction
  rw [sum_congr (show fixed X H R = fixed X H R from rfl) fixed_dot,sum_const,nsmul_eq_mul] at e
  have hn := f.fixed_card
  have h1 := ub R
  rw [f.hall.row_card] at h1
  have h2 := ub (moved X H R)
  have key : And ((moved X H R).card = 6)
      (And (Iff (Membership.mem C c) (Membership.mem C b)) (X i c = X i b)) := by
    rcases f.hall.sign i c with a|a <;> rcases f.hall.sign i b with d|d <;>
      rw [a,d] at e <;> norm_num at e <;> split at e <;> try omega
    all_goals exact And.intro (by omega) (And.intro (by assumption) (by omega))
  have off : Not (Membership.mem C c) := by
    intro hc
    have hb := key.2.1.mp hc
    have z (l) (hl : Membership.mem (fixed X H R) l) : X l c + X l b = 0 := by
      have a := f.double_dot hi hne he.2 hl
      rw [key.2.2] at a
      rcases f.hall.sign i b with d|d <;> rw [d] at a <;> omega
    have t := over_large (fun l => X l c + X l b) X H R
    rw [sum_eq_zero z,add_zero,sum_add_distrib,sum_add_distrib] at t
    have a : ((compl R).sum fun l => X l c) = 8 := (f.transpose.long c).trans (ite_eq_left hc)
    have d : ((compl R).sum fun l => X l b) = 8 := (f.transpose.long b).trans (ite_eq_left hb)
    have u := (part_bounds f.hall.sign.transpose (moved X H R) c).2
    have v := (part_bounds f.hall.sign.transpose (moved X H R) b).2
    change ((moved X H R).sum fun l => X l c) <= (moved X H R).card at u
    change ((moved X H R).sum fun l => X l b) <= (moved X H R).card at v
    omega
  have off' : Not (Membership.mem C b) := mt key.2.1.mpr off
  refine And.intro key.1 (Eq.trans (unchanged ?_).2 (f.short i))
  intro j hj
  by_contra hx
  have mem : Membership.mem (changed X H i) j := mem_filter.mpr (And.intro (mem_univ _) hx)
  rw [he.2,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl <;> contradiction

end NearMiss.Levels.Twenty
