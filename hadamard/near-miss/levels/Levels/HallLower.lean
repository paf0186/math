module

public import Levels.HallScore

/-! Equality at the lower energy bound is impossible for the two positive cuts. -/
@[expose] public section
namespace NearMiss.Levels
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall
variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)} {i c : Fin n}

theorem edit_cap (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hd : d X H = (n:Int)-4) (hc : Ne (X i c) (H i c)) :
    score X i c <= 8 := by
  have eq := mark_flip X h.sign i c
  have lo := (Sharp.bounds (flip_sign h.sign i c) hh).1
  rw [edit_at h.sign hh.1 hc,hd] at lo
  rw [energy h] at eq
  linarith

theorem corner_expensive (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hd : d X H = (n:Int)-4) (hn : 12 < n) (hi : Membership.mem R i)
    (hp : 0 < k X H i) : (n:Int)-4 < 4 * k X H i := by
  cases hall_scores h with | intro t ht =>
    by_cases ex : Exists fun c => And (Membership.mem C c) (Ne (X i c) (H i c))
    . cases ex with | intro c hc =>
        have hu := edit_cap h hh hd hc.2
        have hl := edit_cost h.sign hh hc.2 (fun j => (hall_dots h j c).2)
        rw [ht.2,ite_eq_left (And.intro hi hc.1)] at hu hl
        rcases h.sign i c with a|a <;> rcases ht.1 with b|b <;>
          rw [a,b] at hu hl <;> omega
    have off (j : Fin n) (hj : Ne (X i j) (H i j)) : Not (Membership.mem C j) :=
      fun h' => ex (Exists.intro j (And.intro h' hj))
    have he : (changed X H i).Nonempty := card_pos.mp (by unfold k at hp; omega)
    cases he with | intro c hc =>
      have hc' := (mem_filter.mp hc).2
      have hb := same_side_bound h.sign hh hc' (fun j hj => by
        simp [h.col_defect,off c hc',off j hj])
      simp only [ht.2,off c hc',and_false,ite_false] at hb
      rcases h.sign i c with a|a <;> rcases ht.1 with b|b <;>
        rw [a,b] at hb <;> omega

theorem small_odd (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hd : d X H = (n:Int)-4) (hi : Membership.mem R i) : k X H i % 2 = 1 := by
  cases h.odd_part hh with | intro U hu =>
    rcases hu.1 with he|he
    . simpa [he,hi] using hu.2 i
    have hl : (compl R).sum (fun _ => (3:Int)) <= (compl R).sum (k X H) := by
      apply sum_le_sum
      intro l hl
      have hk : k X H l % 2 = 1 := by simpa [he,hl] using hu.2 l
      have := large_cost h hh hd (mem_compl.mp hl)
      omega
    have h1 : (compl R).sum (k X H) <= d X H :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => k_nonneg X H l
    rw [sum_const,nsmul_eq_mul] at hl
    have h2 := card_add_card_compl R
    rw [Fintype.card_fin,h.row_card] at h2
    have := h.order_ge
    omega

theorem singleton_dot (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hi : Membership.mem R i) (hc : changed X H i = {c}) {l : Fin n}
    (hl : Not (Membership.mem R l)) (hk : k X H l = 0) :
    X i c * X l c = 1 := by
  have hli : Ne l i := by rintro rfl; contradiction
  have hm (b : Fin n) : Iff (Ne (X i b) (H i b)) (b = c) := by
    have e := congrArg (fun T : Finset (Fin n) => Membership.mem T b) hc
    simpa [changed] using Iff.of_eq e
  have ed (b : Fin n) : Cutoff.flip X i c i b = H i b := by
    by_cases he : b = c
    . subst b
      have h' := (hm c).mpr rfl
      simp only [Cutoff.flip,Matrix.of_apply,ite_true]
      rcases h.sign i c with a|a <;> rcases hh.1 i c with e|e <;> omega
    have same : X i b = H i b := by by_contra hn; exact he ((hm b).mp hn)
    simp [Cutoff.flip,he,same]
  have el (b : Fin n) : Cutoff.flip X i c l b = H l b := by
    have hz : changed X H l = EmptyCollection.emptyCollection :=
      card_eq_zero.mp (by unfold k at hk; omega)
    have hm' : Not (Membership.mem (changed X H l) b) := by simp [hz]
    simpa [Cutoff.flip,hli] using (show X l b = H l b by simpa [changed] using hm')
  have ho : defect (Cutoff.flip X i c) i l = 0 := by
    have eq : rowDot (Cutoff.flip X i c) i l = rowDot H i l := by simp [rowDot,ed,el]
    simp [defect_eq,eq,hh.rowDot_eq]
  rw [defect_flip X i c l hli,h.row_defect] at ho
  simp only [hi,hl,iff_false,not_true_eq_false,ite_false] at ho
  linarith

theorem twelve_excludes_one (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hd : d X H = (n:Int)-4) (hn : n = 12) (hi : Membership.mem R i) : Ne (k X H i) 1 := by
  intro hk
  have h1 : R.sum (fun _ => (1:Int)) <= R.sum (k X H) := by
    apply sum_le_sum
    intro j hj
    have := small_odd h hh hd hj
    have := k_nonneg X H j
    omega
  rw [sum_const,nsmul_eq_mul,h.row_card] at h1
  have sum : R.sum (k X H) + (compl R).sum (k X H) = (n:Int)-4 :=
    (sum_add_sum_compl R (k X H)).trans hd
  have h2 := card_add_card_compl R
  rw [Fintype.card_fin,h.row_card] at h2
  have hc : (changed X H i).card = 1 := by unfold k at hk; omega
  cases card_eq_one.mp hc with | intro c he =>
    have ch : Ne (X i c) (H i c) := (mem_filter.mp (show Membership.mem (changed X H i) c by
      simp [he])).2
    have cap := edit_cap h hh hd ch
    have hs : score X i c = (compl R).sum (fun j => 2 * (X i c * X j c)) := by
      rw [score,Matrix.mul_apply,<- sum_add_sum_compl R,sum_eq_zero (s := R)
        (fun j hj => by simp [h.row_defect,hi,hj]),zero_add,mul_sum]
      apply sum_congr rfl
      intro j hj
      simp [h.row_defect,hi,mem_compl.mp hj]
      ring
    have ub : (compl R).sum (fun j => 3 * (2 - 2*(X i c * X j c))) <=
        (compl R).sum (fun j => 4 * k X H j) := by
      apply sum_le_sum
      intro j hj
      rcases large_cost h hh hd (mem_compl.mp hj) with hz|hz
      . rw [singleton_dot h hh hi he (mem_compl.mp hj) hz,hz]; decide
      rcases h.sign i c with a|a <;> rcases h.sign j c with b|b <;> rw [a,b] <;> omega
    rw [<- mul_sum,sum_sub_distrib,<- hs,sum_const,nsmul_eq_mul,<- mul_sum] at ub
    change _ <= 4 * (compl R).sum (k X H) at ub
    omega

theorem hall_lower (h : PositiveHallDefect X R C) (hh : IsHadamard H) :
    (n:Int)-2 <= d X H := by
  have h0 := h.distance_lower hh
  have h1 := h.distance_even hh
  have hn := h.order_ge
  have hm := h.order_mod
  by_contra he
  have hd : d X H = (n:Int)-4 := by omega
  have cost (i : Fin n) (hi : Membership.mem R i) : (n:Int)-4 < 4 * k X H i := by
    have hp := small_odd h hh hd hi
    have hk := k_nonneg X H i
    by_cases ht : n = 12
    . have := twelve_excludes_one h hh hd ht hi
      omega
    exact corner_expensive h hh hd (by omega) hi (by omega)
  have hu : R.sum (fun _ => (n:Int)-4) < R.sum (fun i => 4 * k X H i) :=
    sum_lt_sum_of_nonempty (card_pos.mp (by rw [h.row_card]; decide)) cost
  have hb : R.sum (k X H) <= d X H :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => k_nonneg X H j
  rw [sum_const,nsmul_eq_mul,h.row_card,<- mul_sum] at hu
  change _ < 4 * R.sum (k X H) at hu
  omega

end NearMiss.Levels
