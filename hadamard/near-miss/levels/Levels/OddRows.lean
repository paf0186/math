module

public import Levels.Parts

/-! The odd edit counts are on the small part of each axis. -/
@[expose] public section
namespace NearMiss.Levels.Tight
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall

variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)} {i j c : Fin n}

theorem edit_pair (hc : Membership.mem C c) (he : Ne (X i c) (H i c))
    (hp : 2 <= portion X H C i) :
    Exists fun b => And (Membership.mem C b) (And (Ne c b) (Ne (X i b) (H i b))) := by
  have h : 0 < portion X H (C.erase c) i := by
    unfold portion at hp
    rw [<- add_sum_erase _ _ hc,ite_eq_left he] at hp
    unfold portion
    omega
  cases portion_some h with | intro b hb =>
    exact Exists.intro b (And.intro (mem_erase.mp hb.1).2
      (And.intro (mem_erase.mp hb.1).1.symm hb.2))

theorem Frame.regular_edit (f : Frame X H R C)
    (hr : |partSum H C i| = 2) (hc : Membership.mem C c) (he : Ne (X i c) (H i c)) :
    And (X i c = 1) (And (portion X H C i = 2) (partSum H C i = -2)) := by
  have hp := portion_pos X H hc he
  have hs := f.edit_sum hc he
  rw [abs_eq (by decide : (0:Int) <= 2)] at hr
  rcases f.hall.sign i c with a|a <;> rw [a] at hs <;> omega

theorem Frame.small_total (f : Frame X H R C) :
    (zeros H.transpose R).card <= R.sum (k X H) := by
  rw [<- portion_sum,zeros,<- sum_boole]
  apply sum_le_sum
  intro c _
  split
  case isFalse => exact portion_nn _ _ _ _
  case isTrue h =>
    by_contra he
    have heq (i : Fin n) (hi : Membership.mem R i) : X.transpose c i = H.transpose c i := by
      by_contra ht
      exact he (portion_pos X.transpose H.transpose hi ht)
    have := (unchanged heq).2
    rw [f.col,h] at this
    contradiction

theorem Frame.large_single (f : Frame X H R C) (h : forall i, Membership.mem R i ->
    k X H i = 0) (hi : Not (Membership.mem R i)) : Ne (k X H i) 1 := by
  intro he
  have hc : (changed X H i).card = 1 := by unfold k at he; omega
  cases card_eq_one.mp hc with | intro c hc =>
    have hsum : R.sum (fun l => X i c * X l c) = R.sum (fun _ => (1:Int)) := by
      apply sum_congr rfl
      intro l hl
      have hli : Ne i l := by rintro rfl; contradiction
      have hm (b : Fin n) : Iff (Ne (X i b) (H i b)) (b = c) := by
        simpa [changed] using Iff.of_eq (congrArg (fun T : Finset (Fin n) => Membership.mem T b) hc)
      have eq (b : Fin n) : X i b * X l b - H i b * H l b =
          if b = c then 2 * (X i c * X l c) else 0 := by
        rw [<- clean (h l hl) b]
        by_cases hb : b = c
        . subst b
          have hne := (hm c).mpr rfl
          have hx : H i c = -X i c := by
            rcases f.hall.sign i c with a|a <;> rcases f.target.1 i c with z|z <;> omega
          rw [ite_eq_left rfl,hx]; ring
        simp [hb,show X i b = H i b from by by_contra hh; exact hb ((hm b).mp hh)]
      have hz : rowDot X i l - rowDot H i l = 2 * (X i c * X l c) := by
        simp [rowDot,<- sum_sub_distrib,eq]
      have hd := f.hall.row_defect i l
      simp [defect_eq,hli,hi,hl] at hd
      rw [f.target.rowDot_eq,ite_eq_right hli,hd] at hz
      omega
    have hcol : R.sum (fun l => X l c) = 2 := f.col c
    rw [<- mul_sum,hcol,sum_const,nsmul_eq_mul,f.hall.row_card] at hsum
    rcases f.hall.sign i c with a|a <;> rw [a] at hsum <;> contradiction

theorem Frame.short (f : Frame X H R C) :
    forall i, k X H i % 2 = if Membership.mem R i then 1 else 0 := by
  cases f.hall.odd_part f.target with | intro U hu =>
    rcases hu.1 with e|e
    . rw [e] at hu
      exact hu.2
    have hl (j : Fin n) (hj : Membership.mem (compl R) j) :
        k X H j % 2 = 1 := by simpa [e,hj] using hu.2 j
    have hs (j : Fin n) (hj : Membership.mem R j) :
        k X H j % 2 = 0 := by simpa [e,hj] using hu.2 j
    have hd : R.sum (k X H) + (compl R).sum (k X H) = (n:Int)-2 :=
      (sum_add_sum_compl R (k X H)).trans f.dist
    have hn := card_add_card_compl R
    rw [Fintype.card_fin,f.hall.row_card] at hn
    have bound : (compl R).sum (fun _ => (1:Int)) <= (compl R).sum (k X H) := by
      apply sum_le_sum
      intro j hj
      have := hl j hj
      have := k_nonneg X H j
      omega
    rw [sum_const,nsmul_eq_mul] at bound
    have hzero : (zeros H.transpose R).card = 0 := by
      have := counts f.target.transpose f.hall.row_card
      have := f.small_total
      omega
    have none (j : Fin n) (hj : Membership.mem R j) : k X H j = 0 := by
      have nn := k_nonneg X H j
      by_contra he
      cases changes (by omega : 0 < k X H j) with | intro c hc =>
        have pp := (f.transpose.regular_edit
          (regular_part f.target.transpose f.hall.row_card hzero c) hj hc).2.1
        cases edit_pair (X := X.transpose) (H := H.transpose) (i := c)
            hj hc (le_of_eq pp.symm) with | intro l hL =>
          have hp : 0 < k X H l := by
            unfold k
            exact_mod_cast card_pos.mpr (Exists.intro c
              (mem_filter.mpr (And.intro (mem_univ _) hL.2.2)) : (changed X H l).Nonempty)
          have hb : k X H j + k X H l <= R.sum (k X H) := by
            rw [<- sum_pair (f := k X H) hL.2.1]
            have sub : ({j,l} : Finset (Fin n)) <= R := insert_subset hj (singleton_subset_iff.mpr hL.1)
            apply sum_le_sum_of_subset_of_nonneg sub
            exact fun z _ _ => k_nonneg X H z
          have := hs l hL.1
          have := hs j hj
          omega
    have lb : (compl R).sum (fun _ => (3:Int)) <= (compl R).sum (k X H) := by
      apply sum_le_sum
      intro j hj
      have := hl j hj
      have := k_nonneg X H j
      have := f.large_single none (mem_compl.mp hj)
      omega
    rw [sum_const,nsmul_eq_mul] at lb
    have := f.hall.order_ge
    have hn' : 0 <= R.sum (k X H) := sum_nonneg fun _ _ => k_nonneg X H _
    exfalso
    omega

theorem Frame.touched (f : Frame X H R C) (hi : Membership.mem R i) : 0 < k X H i := by
  have ht := f.short i
  rw [ite_eq_left hi] at ht
  have := k_nonneg X H i
  omega

end NearMiss.Levels.Tight
