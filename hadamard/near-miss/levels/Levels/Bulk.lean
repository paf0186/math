module

public import Levels.Star

/-! With a constant line on each axis only order twelve is possible. -/
@[expose] public section
namespace NearMiss.Levels.Tight
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall
variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)} {i j c : Fin n}

theorem Frame.normal_large (f : Frame X H R C) (hi : Not (Membership.mem R i)) :
    |partSum H C i| = 2 := by
  cases f.centers.1 with | intro j hj =>
    rcases small_four f.target.1 f.hall.col_card i with h|h|h
    . exact False.elim (hi (f.singleton (mem_filter.mpr (And.intro (mem_univ _) h))).1)
    . exact h
    have hm : Membership.mem (constants H C) i := mem_filter.mpr (And.intro (mem_univ _) h)
    rw [(f.rest hj).2,mem_singleton] at hm
    rw [hm] at hi
    exact False.elim (hi hj.1)

theorem Frame.wing (f : Frame X H R C) (hi : Membership.mem R i)
    (hc : Not (Membership.mem C c)) : X i c = H i c := by
  by_contra he
  have h0 (j : Fin n) (hj : Membership.mem R j) (he' : Ne (X j c) (H j c)) :
      Not (Membership.mem (zeros H C) j) := by
    intro hz
    have hs : partSum H C j = 0 := (mem_filter.mp hz).2
    have h := f.outside hc he'
    rw [hs,mul_zero] at h
    contradiction
  have dp := (f.transpose.regular_edit (f.transpose.normal_large hc) hi he).2.1
  cases edit_pair (X := X.transpose) (H := H.transpose) (i := c)
      hi he (le_of_eq dp.symm) with | intro j hj =>
    cases f.centers.1 with | intro l hl =>
      have h1 := h0 i hi he
      have h2 := h0 j hj.1 hj.2.2
      rw [(f.rest hl).1,mem_erase] at h1 h2
      have heq : i = l := by by_contra ha; exact h1 (And.intro ha hi)
      have heq' : j = l := by by_contra ha; exact h2 (And.intro ha hj.1)
      exact hj.2.1 (heq.trans heq'.symm)

theorem Frame.cost_center (f : Frame X H R C) (h : center H R C i) : k X H i = 3 := by
  have h0 := (unchanged (X := X) (H := H) (i := i) (C := compl C)
    (fun c hc => f.wing h.1 (mem_compl.mp hc))).1
  have he := portion_split X H C i
  have ht := f.touched h.1
  cases portion_some (by omega : 0 < portion X H C i) with | intro c hc =>
    have hh := f.edit_sum hc.1 hc.2
    rw [h.2] at hh
    rcases f.hall.sign i c with a|a <;> rw [a] at hh <;> omega

theorem Frame.small_cost (f : Frame X H R C) : R.sum (k X H) = 6 := by
  cases f.centers.1 with | intro i hi =>
    have rest (j : Fin n) (hj : Membership.mem (R.erase i) j) : k X H j = 1 := by
      rw [<- (f.rest hi).1] at hj
      cases (f.singleton hj).2 with | intro c hc => simp [k,hc.2.2]
    rw [<- add_sum_erase _ _ hi.1,f.cost_center hi,sum_congr rfl rest,
      sum_const,nsmul_eq_mul,card_erase_of_mem hi.1,f.hall.row_card]
    decide

theorem Frame.short_dot (f : Frame X H R C) :
    R.sum (fun i => partSum H C i * partSum H (compl C) i) = -2*((n:Int)-4) := by
  cases f.centers.1 with | intro i hi =>
    have rest (j : Fin n) (hj : Membership.mem (R.erase i) j) :
        partSum H C j * partSum H (compl C) j = 0 := by
      rw [<- (f.rest hi).1] at hj
      rw [show partSum H C j = 0 from (mem_filter.mp hj).2,zero_mul]
    have hg := (unchanged (X := X) (H := H) (i := i) (C := compl C)
      (fun c hc => f.wing hi.1 (mem_compl.mp hc))).2
    rw [<- add_sum_erase _ _ hi.1,sum_eq_zero rest,hi.2,hg]
    linarith [f.far i hi.1]

theorem Frame.bulk_dot (f : Frame X H R C) :
    (compl R).sum (fun i => partSum H C i * partSum H (compl C) i) =
      4*((n:Int)-4) - 4*(compl R).sum (k X H) := by
  have dot (j : Fin n) (hj : Membership.mem (compl R) j) :
      partSum H C j * partSum H (compl C) j = 4 - 4*k X H j := by
    have h0 : forall c, Membership.mem C c -> X j c = H j c :=
      fun c hc => f.transpose.wing hc (mem_compl.mp hj)
    have h2 := (unchanged h0).2.trans (f.row j)
    have hp (c : Fin n) (hc : Membership.mem (compl C) c) (he : Ne (X j c) (H j c)) :
        X j c = 1 := by
      have h := f.outside (mem_compl.mp hc) he
      rw [h2] at h
      rcases f.hall.sign j c with h'|h' <;> omega
    have h3 : partSum X (compl C) j = 2 := by
      cases card_pos.mp (by rw [f.hall.col_card]; decide : 0 < C.card) with | intro c hc =>
        have ch := inside_mul f.hall X hc j
        rw [<- intertwine,Matrix.mul_apply,<- sum_add_sum_compl R,
          sum_eq_zero (s := compl R) (fun l hl => by
            simp [f.hall.row_defect,mem_compl.mp hj,mem_compl.mp hl]),add_zero] at ch
        have lhs : (R.sum fun l => defect X j l * X l c) = 2 * partSum X.transpose R c := by
          rw [partSum,mul_sum]
          exact sum_congr rfl fun l hl => by simp [f.hall.row_defect,mem_compl.mp hj,hl]
        rw [lhs,f.col] at ch
        omega
    have hk := portion_split X H C j
    rw [(unchanged h0).1,zero_add] at hk
    rw [h2,sum_change f.hall.sign f.target hp,h3,hk]; ring
  have hn := card_add_card_compl R
  rw [Fintype.card_fin,f.hall.row_card] at hn
  rw [sum_congr rfl dot,sum_sub_distrib,sum_const,nsmul_eq_mul,<- mul_sum]
  change _ - 4*(compl R).sum (k X H) = _
  omega

theorem Frame.order (f : Frame X H R C) : n = 12 := by
  have h := parts_dot f.target C (compl C)
  have hv (c : Fin n) (hc : Membership.mem C c) :
      (compl C).sum (fun b => if c=b then (n:Int) else 0) = 0 := by simp [hc]
  rw [sum_eq_zero hv,<- sum_add_sum_compl R,f.short_dot,f.bulk_dot] at h
  have hk : R.sum (k X H) + (compl R).sum (k X H) = (n:Int)-2 :=
    (sum_add_sum_compl R (k X H)).trans f.dist
  rw [f.small_cost] at hk
  omega

end NearMiss.Levels.Tight
