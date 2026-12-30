module

public import Levels.Flat

/-! The singleton changes in the corner have a common column. -/
@[expose] public section
namespace NearMiss.Levels.Tight
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall
variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)} {i j c b : Fin n}

theorem Frame.agree (f : Frame X H R C) (hi : Membership.mem R i)
    (hj : Membership.mem R j) (hc : Membership.mem C c) (hb : Membership.mem C b)
    (h1 : changed X H i = {c}) (h2 : changed X H j = {b})
    (hp : X i c = 1) (hq : X j b = 1) : c = b := by
  by_contra hne
  have ho : (univ.sum fun l => X l c * X l b) = 0 := by
    have h := f.hall.col_defect c b
    rw [defect_eq,ite_eq_right hne,ite_eq_left (iff_of_true hc hb),sub_zero] at h
    exact h
  have hr : 0 <= R.sum (fun l => X l c * X l b) := by
    have h : R.sum (fun l => X l c + X l b - 1) <= R.sum (fun l => X l c * X l b) := by
      apply sum_le_sum
      intro l _
      rcases f.hall.sign l c with x|x <;> rcases f.hall.sign l b with y|y <;>
        rw [x,y] <;> decide
    have u : R.sum (fun l => X l c) = 2 := f.col c
    have v : R.sum (fun l => X l b) = 2 := f.col b
    rw [sum_sub_distrib,sum_add_distrib,u,v,sum_const,nsmul_eq_mul,f.hall.row_card] at h
    omega
  have hl : (compl R).sum (fun _ => (1:Int)) <=
      (compl R).sum (fun l => X l c * X l b + k X H l) := by
    apply sum_le_sum
    intro l h
    have hl' := mem_compl.mp h
    by_cases hk : k X H l = 0
    . have a := singleton_dot f.hall f.target hi h1 hl' hk
      have d := singleton_dot f.hall f.target hj h2 hl' hk
      rw [hp,one_mul] at a
      rw [hq,one_mul] at d
      rw [a,d,hk]; decide
    have e := f.short l
    rw [ite_eq_right hl'] at e
    have := k_nonneg X H l
    rcases f.hall.sign l c with x|x <;> rcases f.hall.sign l b with y|y <;>
      rw [x,y] <;> omega
  have hs : R.sum (fun _ => (1:Int)) <= R.sum (k X H) :=
    sum_le_sum fun _ hm => f.touched hm
  have hd : R.sum (k X H) + (compl R).sum (k X H) = (n:Int)-2 :=
    (sum_add_sum_compl R (k X H)).trans f.dist
  rw [sum_const,nsmul_eq_mul,f.hall.row_card] at hs
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hl
  change _ <= _ + (compl R).sum (k X H) at hl
  rw [<- sum_add_sum_compl R] at ho
  have hn := card_add_card_compl R
  rw [Fintype.card_fin,f.hall.row_card] at hn
  omega

def center (H : Mat n) (R C : Finset (Fin n)) (i : Fin n) : Prop :=
  And (Membership.mem R i) (partSum H C i = -4)

theorem Frame.opposite (f : Frame X H R C) (hz : 0 < (zeros H C).card) :
    Exists (center H.transpose C R) := by
  cases card_pos.mp hz with | intro i hi =>
    cases (f.singleton hi).2 with | intro c hc =>
      have eq (j : Fin n) (hj : Membership.mem (zeros H C) j) :
          Ne (X j c) (H j c) := by
        cases (f.singleton hj).2 with | intro b hb =>
          have eb := f.agree (f.singleton hi).1 (f.singleton hj).1 hc.1 hb.1
            hc.2.2 hb.2.2 hc.2.1 hb.2.1
          exact (mem_filter.mp (show Membership.mem (changed X H j) c by
            rw [hb.2.2]; simp [eb])).2
      have hp : (zeros H C).sum (fun _ => (1:Int)) <= portion X.transpose H.transpose R c := by
        apply le_trans (b := (zeros H C).sum
          (fun j => if Ne (X.transpose c j) (H.transpose c j) then (1:Int) else 0))
        . apply sum_le_sum
          intro j hj
          exact le_of_eq (ite_eq_left (eq j hj)).symm
        apply sum_le_sum_of_subset_of_nonneg
          (show zeros H C <= R from fun _ hj => (f.singleton hj).1)
        exact fun _ _ _ => by split <;> decide
      rw [sum_const,nsmul_eq_mul,(f.three hz).1] at hp
      have hh := f.transpose.edit_sum (i := c) (f.singleton hi).1 (eq i hi)
      have hei : X.transpose c i = 1 := hc.2.1
      rw [hei] at hh
      refine Exists.intro c (And.intro hc.1 ?_)
      have h4 := small_four f.target.transpose.1 f.hall.row_card c
      rw [abs_eq (by decide : (0:Int)<=2),abs_eq (by decide : (0:Int)<=4)] at h4
      omega

theorem center.mem (h : center H R C i) : Membership.mem (constants H C) i :=
  mem_filter.mpr (And.intro (mem_univ _) (by rw [h.2]; decide))

theorem Frame.rest (f : Frame X H R C) (h : center H R C i) :
    And (zeros H C = R.erase i) (constants H C = {i}) := by
  have hp := counts f.target f.hall.col_card
  have h1 := card_pos.mpr (Exists.intro i h.mem : (constants H C).Nonempty)
  have ht := f.three (by omega)
  constructor
  . apply eq_of_subset_of_card_le
    . intro j hj
      have hn : Ne j i := by
        rintro rfl
        have he : partSum H C j = 0 := (mem_filter.mp hj).2
        have := h.2
        omega
      exact mem_erase.mpr (And.intro hn (f.singleton hj).1)
    rw [card_erase_of_mem h.1,f.hall.row_card,ht.1]
  symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr h.mem)
  rw [ht.2,card_singleton]

theorem Frame.centers (f : Frame X H R C) :
    And (Exists (center H R C)) (Exists (center H.transpose C R)) := by
  have back (hc : Exists (center H.transpose C R)) : Exists (center H R C) := by
    cases hc with | intro c hc =>
      have hp := counts f.target.transpose f.hall.row_card
      have h1 := card_pos.mpr (Exists.intro c hc.mem : (constants H.transpose R).Nonempty)
      simpa using f.transpose.opposite (by omega)
  have forth (hr : Exists (center H R C)) : Exists (center H.transpose C R) := by
    cases hr with | intro i hi =>
      have hp := counts f.target f.hall.col_card
      have h1 := card_pos.mpr (Exists.intro i hi.mem : (constants H C).Nonempty)
      exact f.opposite (by omega)
  rcases f.some_zero with hz|hz
  . exact And.intro (back (f.opposite hz)) (f.opposite hz)
  have hr : Exists (center H R C) := by simpa using f.transpose.opposite hz
  exact And.intro hr (forth hr)

end NearMiss.Levels.Tight
