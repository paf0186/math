module

public import Levels.Twenty.Moments
public import Levels.Twenty.Profiles

/-! Necessary conditions on one row, from signs and the edit inequality. -/
@[expose] public section
namespace NearMiss.Levels.Twenty
open Finset Cutoff Tight _root_.Levels
variable {X H : Mat 20} {R C S : Finset (Fin 20)} {i c : Fin 20}

theorem part_bounds (hs : IsSign H) (S : Finset (Fin 20)) (i : Fin 20) :
    And (-(S.card:Int) <= partSum H S i) (partSum H S i <= (S.card:Int)) := by
  have l : (S.sum fun _ => (-1:Int)) <= partSum H S i :=
    sum_le_sum fun j _ => by rcases hs i j with e|e <;> omega
  have r : partSum H S i <= (S.sum fun _ => (1:Int)) :=
    sum_le_sum fun j _ => by rcases hs i j with e|e <;> omega
  simp only [sum_const,nsmul_eq_mul,mul_neg,mul_one] at l r
  exact And.intro l r

theorem portion_le (X H : Mat 20) (S : Finset (Fin 20)) (i : Fin 20) :
    portion X H S i <= S.card := by
  have e : portion X H S i <= S.sum (fun _ => (1:Int)) :=
    sum_le_sum fun _ _ => by split <;> decide
  simpa using e

theorem part_changes (hx : IsSign X) (hh : IsHadamard H) {v : Int}
    (he : forall j, Membership.mem S j -> Ne (X i j) (H i j) -> 0 <= X i j * v) :
    let x := partSum X S i - partSum H S i
    let a := portion X H S i
    And (|x| <= 2*a) (And ((x-2*a)%4 = 0)
      (And (0 <= x*v) (Ne v 0 -> |x| = 2*a))) := by
  dsimp only
  have h (j : Fin 20) : |X i j - H i j| =
      2 * (if Ne (X i j) (H i j) then (1:Int) else 0) := by
    rcases hx i j with a|a <;> rcases hh.1 i j with b|b <;> rw [a,b] <;> decide
  constructor
  . unfold partSum portion
    rw [<- sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => h j))
  constructor
  . apply Int.dvd_iff_emod_eq_zero.mp
    unfold partSum portion
    rw [<- sum_sub_distrib,mul_sum,<- sum_sub_distrib]
    apply dvd_sum
    intro j _
    rcases hx i j with a|a <;> rcases hh.1 i j with b|b <;> rw [a,b] <;> decide
  have nn := portion_nn X H S i
  rcases lt_trichotomy v 0 with hv|hv|hv
  . have hs := sum_change hx hh (i := i) (C := S) (s := -1) (by
      intro j hj hne
      have e := he j hj hne
      rcases hx i j with a|a <;> rw [a] at e <;> omega)
    rw [hs]
    exact And.intro (mul_nonneg_of_nonpos_of_nonpos (by omega) hv.le)
      (fun _ => by rw [abs_of_nonpos (by omega)]; omega)
  . simp [hv]
  have hs := sum_change hx hh (i := i) (C := S) (s := 1) (by
    intro j hj hne
    have e := he j hj hne
    rcases hx i j with a|a <;> rw [a] at e <;> omega)
  rw [hs]
  exact And.intro (mul_nonneg (by omega) hv.le)
    (fun _ => by rw [abs_of_nonneg (by omega)]; omega)

theorem Candidate.inside (f : Candidate X H R C) (hc : Membership.mem C c)
    (he : Ne (X i c) (H i c)) : 0 <= X i c * partSum H (compl C) i := by
  have h := edit_bound f.hall.sign f.target he
  rw [inside_mul f.hall H hc,f.dist] at h
  rw [mul_left_comm (X i c)] at h
  omega

theorem Candidate.outside (f : Candidate X H R C) (hc : Membership.mem (compl C) c)
    (he : Ne (X i c) (H i c)) : 0 <= X i c * partSum H C i := by
  have h := edit_bound f.hall.sign f.target he
  rw [outside_mul f.hall H (mem_compl.mp hc),f.dist] at h
  rw [mul_left_comm (X i c)] at h
  omega

theorem Candidate.row_mem (f : Candidate X H R C) {stage : Nat} {small : Bool}
    (hi : Iff (Membership.mem R i) (small = true))
    (lo : floorCost stage small <= k X H i)
    (par : k X H i % 2 = floorCost stage small % 2)
    (two : 2 <= stage -> small = false -> k X H i = 2 -> partSum H C i = 2)
    (one : 2 <= stage -> small = true -> k X H i = 1 -> partSum H C i = 0)
    (three : stage = 4 -> small = true -> 3 <= k X H i)
    (wing : stage = 4 -> portion X H (compl C) i <= 2) :
    Membership.mem (pool stage small) (row X H C i) := by
  have ha := part_changes f.hall.sign f.target (S := C) (i := i)
    (v := partSum H (compl C) i) (fun _ hc he => f.inside hc he)
  have hb := part_changes f.hall.sign f.target (S := compl C) (i := i)
    (v := partSum H C i) (fun _ hc he => f.outside hc he)
  have hl : partSum X (compl C) i = old small := by simp only [f.long,hi,old]
  rw [f.short] at ha
  rw [hl] at hb
  have hu := part_bounds f.target.1 C i
  have hv := part_bounds f.target.1 (compl C) i
  rw [f.hall.col_card] at hu
  rw [f.transpose.large] at hv
  have hs := portion_split X H C i
  have hk : k X H i <= 20 := (single_le_sum (s := univ)
    (f := k X H) (fun j _ => k_nonneg X H j) (mem_univ i)).trans f.dist.le
  have eo : old small % 2 = 0 := by cases small <;> decide
  apply member (And.intro (k_nonneg X H i) hk) (by omega) (by omega) (by omega) (by omega)
  refine And.intro lo (And.intro par (And.intro (by omega) (And.intro (by omega)
    (And.intro ha.2.2.1 (And.intro hb.2.2.1 (And.intro ?_ (And.intro two
    (And.intro one (And.intro three ?_)))))))))
  . intro hu hv
    have := ha.2.2.2 hv
    have := hb.2.2.2 hu
    omega
  intro st
  have := wing st
  have hl' := portion_le X H C i
  rw [f.hall.col_card] at hl'
  refine And.intro (by omega) (And.intro (by omega) ?_)
  intro nv
  have := ha.2.2.2 nv
  omega

end NearMiss.Levels.Twenty
