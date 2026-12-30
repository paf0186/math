module

public import Levels.Twenty.Row

/-! The search omits no multiset of rows satisfying the local tests. -/
@[expose] public section
namespace NearMiss.Levels.Twenty
open Finset Cutoff Tight _root_.Levels
variable {X H : Mat 20} {R C : Finset (Fin 20)} {stage : Nat}

theorem charge {S : Finset (Fin 20)} {g : Fin 20 -> Int} {a : Int}
    (lo : forall i, Membership.mem S i -> a <= g i) :
    And ((S.card:Int)*a <= S.sum g)
      (forall i, Membership.mem S i -> g i - a <= S.sum g - (S.card:Int)*a) := by
  have h : S.sum (fun _ => a) <= S.sum g := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul] at h
  refine And.intro h ?_
  intro i hi
  have e := single_le_sum (f := fun j => g j - a)
    (fun j hj => sub_nonneg.mpr (lo j hj)) hi
  rwa [sum_sub_distrib,sum_const,nsmul_eq_mul] at e

theorem Candidate.budget (f : Candidate X H R C) :
    R.sum (k X H) + (moved X H R).sum (k X H) = 20 := by
  have h := congrArg Stat.cost f.mass
  exact h

theorem Candidate.fits (f : Candidate X H R C)
    (sa : forall i, Membership.mem R i -> floorCost stage true <= k X H i)
    (sb : forall i, Membership.mem (moved X H R) i -> floorCost stage false <= k X H i)
    (pa : forall i, Membership.mem R i -> k X H i % 2 = floorCost stage true % 2)
    (pb : forall i, Membership.mem (moved X H R) i -> k X H i % 2 = floorCost stage false % 2)
    (two : 2 <= stage -> forall i, Membership.mem (moved X H R) i ->
      k X H i = 2 -> partSum H C i = 2)
    (one : 2 <= stage -> forall i, Membership.mem R i -> k X H i = 1 -> partSum H C i = 0)
    (three : stage = 4 -> forall i, Membership.mem R i -> 3 <= k X H i)
    (wing : stage = 4 -> forall i, portion X H (compl C) i <= 2) :
    possible stage (moved X H R).card = true := by
  let M := moved X H R
  let m := M.card
  let g := row X H C
  have a := charge sa
  have b := charge sb
  rw [f.hall.row_card] at a
  have hd := f.budget
  have small (i) (hi : Membership.mem R i) :
      Membership.mem (options stage m true) (g i) := by
    refine List.mem_filter.mpr (And.intro
      (f.row_mem (iff_of_true hi rfl) (sa i hi) (pa i hi)
        (fun _ h => nomatch h) (fun st _ => one st i hi) (fun st _ => three st i hi)
        (fun st => wing st i)) (decide_eq_true ?_))
    change k X H i <= limit stage (moved X H R).card true
    unfold limit
    have := a.2 i hi
    omega
  have large (i) (hi : Membership.mem M i) :
      Membership.mem (options stage m false) (g i) := by
    have he : Not (Membership.mem R i) := mem_compl.mp (mem_filter.mp hi).1
    refine List.mem_filter.mpr (And.intro
      (f.row_mem (iff_of_false he (by decide)) (sb i hi) (pb i hi)
        (fun st _ => two st i hi) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun st => wing st i)) (decide_eq_true ?_))
    change k X H i <= limit stage (moved X H R).card false
    unfold limit
    have := b.2 i hi
    omega
  have mass : plus (total g R) (total g M) = goal m := f.mass
  change possible stage m = true
  unfold possible
  dsimp only
  rw [<- mass]
  apply chooseRows_ok g _ _ _ f.hall.row_card _ small sa b.1
  have e : total g M = plus (total g M) zero := by simp [plus,zero]
  rw [e]
  exact chooseRows_ok g _ _ (by decide) rfl _ large sb (by decide)

end NearMiss.Levels.Twenty
