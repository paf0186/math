module

public import Levels.Normalize

/-! Equality in the edit bound and a common orientation for both cuts. -/
@[expose] public section
namespace NearMiss.Levels.Tight
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall

variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)} {i c : Fin n}

def partSum (Y : Mat n) (T : Finset (Fin n)) (a : Fin n) : Int := T.sum (Y a)

structure Frame (X H : Mat n) (R C : Finset (Fin n)) : Prop where
  hall : PositiveHallDefect X R C
  target : IsHadamard H
  dist : d X H = (n:Int)-2
  row : forall i, partSum X C i = 2
  col : forall c, partSum X.transpose R c = 2
  far : forall i, Membership.mem R i -> 2 * partSum X (compl C) i = (n:Int)-4
  dual : forall c, Membership.mem C c -> 2 * partSum X.transpose (compl R) c = (n:Int)-4

theorem Frame.transpose (f : Frame X H R C) : Frame X.transpose H.transpose C R := by
  refine Frame.mk (PositiveHallDefect.mk f.hall.sign.transpose f.hall.order_ge
    f.hall.order_mod f.hall.col_card f.hall.row_card f.hall.col_defect
    (by rw [Matrix.transpose_transpose]; exact f.hall.row_defect))
    f.target.transpose ?_ f.col ?_ f.dual ?_
  . rw [<- f.dist,d_sum,d_sum,sum_comm]
    rfl
  . rw [Matrix.transpose_transpose]; exact f.row
  . rw [Matrix.transpose_transpose]; exact f.far

theorem outside_mul (h : PositiveHallDefect X R C) (Y : Mat n)
    (hc : Not (Membership.mem C c)) (i : Fin n) :
    (Y * defect X.transpose) i c = 2 * partSum Y C i := by
  rw [Matrix.mul_apply,<- sum_add_sum_compl C,sum_eq_zero (s := compl C) (fun j hj => by
    simp [h.col_defect,mem_compl.mp hj,hc]),add_zero,partSum,mul_sum]
  exact sum_congr rfl fun j hj => by simp [h.col_defect,hj,hc,mul_comm]

theorem inside_mul (h : PositiveHallDefect X R C) (Y : Mat n)
    (hc : Membership.mem C c) (i : Fin n) :
    (Y * defect X.transpose) i c = 2 * partSum Y (compl C) i := by
  rw [Matrix.mul_apply,<- sum_add_sum_compl C,sum_eq_zero (s := C) (fun j hj => by
    simp [h.col_defect,hj,hc]),zero_add,partSum,mul_sum]
  exact sum_congr rfl fun j hj => by simp [h.col_defect,mem_compl.mp hj,hc,mul_comm]

theorem Frame.outside (f : Frame X H R C) (hc : Not (Membership.mem C c))
    (he : Ne (X i c) (H i c)) : 2 <= X i c * partSum H C i := by
  have h := edit_bound f.hall.sign f.target he
  rw [outside_mul f.hall H hc,f.dist] at h
  linarith

theorem Frame.inside (f : Frame X H R C) (hc : Membership.mem C c)
    (he : Ne (X i c) (H i c)) : 2 <= X i c * partSum H (compl C) i := by
  have h := edit_bound f.hall.sign f.target he
  rw [inside_mul f.hall H hc,f.dist] at h
  linarith

theorem Frame.uniform (f : Frame X H R C) {b : Fin n}
    (hc : Membership.mem C c) (hb : Membership.mem C b)
    (he : Ne (X i c) (H i c)) (hg : Ne (X i b) (H i b)) : X i c = X i b := by
  have h := f.inside hc he
  have h' := f.inside hb hg
  rcases f.hall.sign i c with e|e <;> rcases f.hall.sign i b with g|g <;>
    rw [e] at h <;> rw [g] at h' <;> omega

theorem saturated (hx : IsSign X) (hh : IsHadamard H) (h : Ne (X i c) (H i c))
    (he : X i c * (H * defect X.transpose) i c = 2 * ((n:Int) - d X H))
    {j b : Fin n} (hj : Ne (X j b) (H j b)) :
    X i c * (H i b * X j b * X j c) = -1 := by
  let g (l e : Fin n) := X i c * (H i e * (X l e - H l e) * X l c)
    + 2 * (if Ne (X l e) (H l e) then (1:Int) else 0)
  have pos (l e : Fin n) : 0 <= g l e := by
    unfold g
    by_cases he : X l e = H l e
    . simp [he]
    rw [ite_eq_left he]
    rcases hx i c with a|a <;> rcases hh.1 i e with b|b <;> rcases hx l c with t|t <;>
      rcases hx l e with f|f <;> rcases hh.1 l e with k|k <;> rw [a,b,t,f,k] <;> decide
  have hs : X i c * (((n:Int) * (X i c-H i c))) = 2 * (n:Int) := by
    rcases hx i c with a|a <;> rcases hh.1 i c with b|b <;>
      rw [a,b] at h <;> first | contradiction | rw [a,b]; ring
  rw [edit_identity X hh,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    mul_add,hs] at he
  have hg : (univ.sum fun l => univ.sum (g l)) = 0 := by
    have eq : X i c * (H * (X-H).transpose * X) i c + 2 * d X H = 0 := by omega
    simp only [g,sum_add_distrib]
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,sum_mul,mul_sum,d_sum]
      using eq
  have hz := (sum_eq_zero_iff_of_nonneg (fun l _ =>
    sum_nonneg (s := univ) (fun e _ => pos l e))).mp hg j (mem_univ j)
  have h0 := (sum_eq_zero_iff_of_nonneg (fun e _ => pos j e)).mp hz b (mem_univ b)
  unfold g at h0
  have hb : H j b = -X j b := by
    rcases hx j b with u|u <;> rcases hh.1 j b with v|v <;> omega
  rw [ite_eq_left hj,hb] at h0
  linarith

theorem Frame.capacity (f : Frame X H R C) (hc : Not (Membership.mem C c))
    (he : Ne (X i c) (H i c)) (hp : X i c = 1) (hs : partSum H C i = 2)
    {j b : Fin n} (hj : Ne (X j b) (H j b)) : H i b * X j b * X j c = -1 := by
  have hb : X i c * (H * defect X.transpose) i c = 2 * ((n:Int) - d X H) := by
    rw [outside_mul f.hall H hc,hp,hs,f.dist]; ring
  simpa [hp] using saturated f.hall.sign f.target he hb hj

end NearMiss.Levels.Tight
