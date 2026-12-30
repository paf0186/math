module

public import Levels.OddRows

/-! A zero sum on at least one of the two parts of size four. -/
@[expose] public section
namespace NearMiss.Levels.Tight
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall
variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)} {i j c : Fin n}

theorem Frame.different (f : Frame X H R C) (hi : Membership.mem R i)
    (hj : Membership.mem R j) (hne : Ne i j) (he : forall c, Membership.mem C c ->
    X i c = X j c) : False := by
  have pos (b : Fin n) (hb : Membership.mem C b) : X i b = 1 := by
    have bound : ({i,j} : Finset (Fin n)).sum (fun l => 1-X l b) <=
        R.sum (fun l => 1-X l b) := by
      apply sum_le_sum_of_subset_of_nonneg (insert_subset hi (singleton_subset_iff.mpr hj))
      intro k _ _
      rcases f.hall.sign k b with a|a <;> omega
    have col : R.sum (fun l => X l b) = 2 := f.col b
    rw [sum_pair hne,sum_sub_distrib,col,sum_const,nsmul_eq_mul,f.hall.row_card,
      <- he b hb] at bound
    rcases f.hall.sign i b with a|a <;> omega
  have h := f.row i
  unfold partSum at h
  rw [sum_congr rfl pos,sum_const,nsmul_eq_mul,f.hall.col_card] at h
  contradiction

theorem Frame.flat_wing (f : Frame X H R C)
    (hr : forall i, |partSum H C i| = 2)
    (hs : forall j, |partSum H.transpose R j| = 2)
    (hi : Membership.mem R i) (hc : Not (Membership.mem C c)) : X i c = H i c := by
  by_contra he
  have hit := f.transpose.regular_edit (hs c) hi he
  cases edit_pair (X := X.transpose) (H := H.transpose) (i := c)
      hi he (le_of_eq hit.2.1.symm) with | intro j hj =>
    have pos (l : Fin n) (hl : Membership.mem R l) (hn : Ne (X l c) (H l c)) :
        And (X l c = 1) (And (partSum H C l = 2)
          (forall b, Membership.mem C b -> X l b = H l b)) := by
      have hp : X l c = 1 := (f.transpose.regular_edit (hs c) hl hn).1
      have h1 := f.outside hc hn
      rw [hp,one_mul] at h1
      have h2 := (abs_le.mp (le_of_eq (hr l))).2
      refine And.intro hp (And.intro (by omega) ?_)
      intro b hb
      by_contra hne
      have := (f.regular_edit (hr l) hb hne).2.2
      omega
    have a := pos i hi he
    have b := pos j hj.1 hj.2.2
    apply f.different hi hj.1 hj.2.1
    intro e he'
    cases changes (f.transpose.touched he') with | intro l hl =>
      have hu := f.capacity hc he a.1 a.2.1 (j := l) (b := e) hl
      have hv := f.capacity hc (i := j) hj.2.2 b.1 b.2.1 (j := l) (b := e) hl
      rw [a.2.2 e he',b.2.2 e he']
      rcases f.hall.sign l e with x|x <;> rcases f.hall.sign l c with y|y <;>
        rw [x,y] at hu hv <;> omega

theorem Frame.some_zero (f : Frame X H R C) :
    Or (0 < (zeros H C).card) (0 < (zeros H.transpose R).card) := by
  by_contra bad
  have hr := regular_part f.target f.hall.col_card
    (by omega : (zeros H C).card = 0)
  have hs := regular_part f.target.transpose f.hall.row_card
    (by omega : (zeros H.transpose R).card = 0)
  cases card_pos.mp (by rw [f.hall.row_card]; decide : 0 < R.card) with | intro l hl =>
    have h0 := (unchanged (X := X) (H := H) (i := l) (C := compl C)
      (fun c hc => f.flat_wing hr hs hl (mem_compl.mp hc))).1
    have hp := portion_split X H C l
    have ht := f.short l
    rw [ite_eq_left hl] at ht
    have := k_nonneg X H l
    cases portion_some (by omega : 0 < portion X H C l) with | intro c hc =>
      have := (f.regular_edit (hr l) hc.1 hc.2).2.1
      omega

theorem Frame.singleton (f : Frame X H R C) (hz : Membership.mem (zeros H C) i) :
    And (Membership.mem R i)
      (Exists fun c => And (Membership.mem C c) (And (X i c = 1) (changed X H i = {c}))) := by
  have hs : partSum H C i = 0 := (mem_filter.mp hz).2
  have h0 : portion X H (compl C) i = 0 := by
    apply (unchanged (X := X) (H := H) (C := compl C) (i := i) ?_).1
    intro c hc
    by_contra he
    have := f.outside (mem_compl.mp hc) he
    rw [hs,mul_zero] at this
    contradiction
  have he : 0 < portion X H C i := by
    by_contra h
    have eq : forall c, Membership.mem C c -> X i c = H i c := by
      intro c hc
      by_contra hh
      have := portion_pos X H hc hh
      omega
    have := (unchanged eq).2
    rw [f.row,hs] at this
    contradiction
  cases portion_some he with | intro c hc =>
    have eq := f.edit_sum hc.1 hc.2
    have hx := f.hall.sign i c
    have h1 : portion X H C i = 1 := by
      rcases hx with h|h <;> rw [h] at eq <;> omega
    rw [h1] at eq
    have hk : k X H i = 1 := by have := portion_split X H C i; omega
    have hr := f.short i
    have hi : Membership.mem R i := by split at hr <;> first | assumption | omega
    refine And.intro hi (Exists.intro c (And.intro hc.1 (And.intro (by omega) ?_)))
    have hm : Membership.mem (changed X H i) c := mem_filter.mpr (And.intro (mem_univ _) hc.2)
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by
      rw [card_singleton]; unfold k at hk; omega) |>.symm

theorem Frame.three (f : Frame X H R C) (hz : 0 < (zeros H C).card) :
    And ((zeros H C).card = 3) ((constants H C).card = 1) := by
  have he : zeros H C <= R := fun _ hi => (f.singleton hi).1
  have := card_le_card he
  have := counts f.target f.hall.col_card
  have := f.hall.row_card
  omega

end NearMiss.Levels.Tight
