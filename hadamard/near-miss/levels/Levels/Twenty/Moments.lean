module

public import Levels.Twenty.Count

/-! Express the moments of a potential repair by the four small rows
and the large rows it actually changes. -/
@[expose] public section
namespace NearMiss.Levels.Twenty
open Finset Cutoff Tight _root_.Levels

variable {X H : Mat 20} {R C : Finset (Fin 20)} {i j c : Fin 20}

structure Candidate (X H : Mat 20) (R C : Finset (Fin 20)) : Prop where
  hall : PositiveHallDefect X R C
  target : IsHadamard H
  dist : d X H = 20
  pos : oriented X R C

theorem Candidate.transpose (f : Candidate X H R C) :
    Candidate X.transpose H.transpose C R := by
  refine Candidate.mk (PositiveHallDefect.mk f.hall.sign.transpose f.hall.order_ge
    f.hall.order_mod f.hall.col_card f.hall.row_card f.hall.col_defect
    (by rw [Matrix.transpose_transpose]; exact f.hall.row_defect))
    f.target.transpose ?_ ?_
  . rw [<- f.dist,d_sum,d_sum,sum_comm]
    rfl
  intro i c
  simpa only [score_transpose,Matrix.transpose_apply,and_comm] using f.pos c i

theorem Candidate.short (f : Candidate X H R C) (i : Fin 20) :
    partSum X C i = 2 := (sums f.hall f.pos).1 i

theorem Candidate.long (f : Candidate X H R C) (i : Fin 20) :
    partSum X (compl C) i = if Membership.mem R i then 8 else 2 := by
  cases card_pos.mp (by rw [f.hall.col_card]; decide : 0 < C.card)
  rename_i c hc
  have h := f.pos i c
  rw [score,intertwine,inside_mul f.hall X hc] at h
  by_cases hr : Membership.mem R i <;> rcases f.hall.sign i c with e|e <;>
    simp [e,hr,hc] at h <;> simp only [hr,ite_true,ite_false] <;> omega

def moved (X H : Mat 20) (R : Finset (Fin 20)) :=
  (compl R).filter fun i => Ne (k X H i) 0

def fixed (X H : Mat 20) (R : Finset (Fin 20)) :=
  (compl R).filter fun i => k X H i = 0

theorem Candidate.large (f : Candidate X H R C) : (compl R).card = 16 := by
  have h := card_add_card_compl R
  rw [Fintype.card_fin,f.hall.row_card] at h
  omega

theorem Candidate.fixed_card (f : Candidate X H R C) :
    (fixed X H R).card + (moved X H R).card = 16 := by
  simpa [fixed,moved,Ne,f.large] using
    card_filter_add_card_filter_not (s := compl R) (fun i => k X H i = 0)

theorem sum_parts (g : Fin 20 -> Int) (X H : Mat 20) (R : Finset (Fin 20)) :
    R.sum g + (moved X H R).sum g + (fixed X H R).sum g = univ.sum g := by
  rw [add_assoc,add_comm ((moved X H R).sum g)]
  unfold fixed moved
  rw [sum_filter_add_sum_filter_not, sum_add_sum_compl]

def row (X H : Mat 20) (C : Finset (Fin 20)) (i : Fin 20) :=
  stat (k X H i) (partSum H C i) (partSum H (compl C) i)

theorem Candidate.mass (f : Candidate X H R C) :
    plus (total (row X H C) R) (total (row X H C) (moved X H R)) =
      Stat.mk 20 (80-4*(16-((moved X H R).card:Int)))
        (320-4*(16-((moved X H R).card:Int))) (-4*(16-((moved X H R).card:Int))) := by
  have eq (i) (hi : Membership.mem (fixed X H R) i) :
      row X H C i = Stat.mk 0 4 4 4 := by
    have h := mem_filter.mp hi
    have he : H i = X i := funext fun j => (clean h.2 j).symm
    unfold row partSum
    rw [h.2,he]
    change stat 0 (partSum X C i) (partSum X (compl C) i) = _
    rw [f.short,f.long,ite_eq_right (mem_compl.mp h.1)]
    rfl
  have split (g : Stat -> Int) :
      (R.sum fun i => g (row X H C i)) + ((moved X H R).sum fun i => g (row X H C i)) +
        (16-((moved X H R).card:Int))*g (Stat.mk 0 4 4 4) =
        univ.sum fun i => g (row X H C i) := by
    have e := sum_parts (fun i => g (row X H C i)) X H R
    have ec : ((fixed X H R).card:Int) = 16-((moved X H R).card:Int) := by
      have := f.fixed_card
      omega
    rwa [sum_congr (show fixed X H R = fixed X H R from rfl)
      (fun i hi => congrArg g (eq i hi)),sum_const,nsmul_eq_mul,ec] at e
  have square (S : Finset (Fin 20)) :
      (univ.sum fun i => partSum H S i * partSum H S i) = S.card * (20:Int) := by
    rw [parts_dot f.target]
    simp
  have cross : (univ.sum fun i => partSum H C i * partSum H (compl C) i) = 0 := by
    rw [parts_dot f.target]
    apply sum_eq_zero
    intro c hc
    simp [hc]
  have h1 := split Stat.cost
  have h2 := split Stat.short
  have h3 := split Stat.long
  have h4 := split Stat.cross
  have hd : univ.sum (k X H) = 20 := f.dist
  simp only [row,stat,hd,square,f.hall.col_card,f.transpose.large,cross] at h1 h2 h3 h4
  simp only [plus,total,row,stat,Stat.mk.injEq]
  omega

end NearMiss.Levels.Twenty
