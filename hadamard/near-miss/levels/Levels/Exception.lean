module

public import Levels.Bulk

/-! The lower endpoint n-2 forces order twelve. -/
@[expose] public section
namespace NearMiss.Levels.Tight
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall
variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)}

def oriented (X : Mat n) (R C : Finset (Fin n)) : Prop :=
  forall i c, score X i c = X i c *
    if And (Membership.mem R i) (Membership.mem C c) then (n:Int)-4 else 4

theorem sums (h : PositiveHallDefect X R C) (ho : oriented X R C) :
    And (forall i, partSum X C i = 2)
      (forall i, Membership.mem R i -> 2 * partSum X (compl C) i = (n:Int)-4) := by
  have ht (i c : Fin n) : (X * defect X.transpose) i c =
      if And (Membership.mem R i) (Membership.mem C c) then (n:Int)-4 else 4 := by
    have e := ho i c
    rw [score,intertwine] at e
    rcases h.sign i c with a|a <;> rw [a] at e <;> omega
  have hn := card_add_card_compl C
  rw [Fintype.card_fin,h.col_card] at hn
  constructor
  . intro i
    cases card_pos.mp (by have := h.order_ge; omega : 0 < (compl C).card) with | intro c hc =>
      have e := ht i c
      rw [outside_mul h X (mem_compl.mp hc),ite_eq_right (by simp [mem_compl.mp hc])] at e
      omega
  intro i hi
  cases card_pos.mp (by rw [h.col_card]; decide : 0 < C.card) with | intro c hc =>
    have e := ht i c
    rw [inside_mul h X hc,ite_eq_left (And.intro hi hc)] at e
    exact e

theorem oriented_order (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hd : d X H = (n:Int)-2) (ho : oriented X R C) : n = 12 := by
  have hc : PositiveHallDefect X.transpose C R :=
    PositiveHallDefect.mk h.sign.transpose h.order_ge h.order_mod h.col_card h.row_card h.col_defect
      (by rw [Matrix.transpose_transpose]; exact h.row_defect)
  have ht : oriented X.transpose C R := by
    intro i c
    simpa only [score_transpose,Matrix.transpose_apply,and_comm] using ho c i
  exact (Frame.mk h hh hd (sums h ho).1 (sums hc ht).1 (sums h ho).2 (sums hc ht).2).order

theorem neg_sign (hx : IsSign X) : IsSign (-X) := by
  intro i c
  rw [Matrix.neg_apply]
  rcases hx i c with a|a <;> omega

theorem neg_defect (X : Mat n) : defect (-X) = defect X := by
  simp [defect]

theorem order_twelve (h : PositiveHallDefect X R C) (hh : IsHadamard H)
    (hd : d X H = (n:Int)-2) : n = 12 := by
  cases hall_scores h with | intro t ht =>
    rcases ht.1 with e|e
    . apply oriented_order h hh hd
      intro i c
      simpa [e] using ht.2 i c
    have hm : PositiveHallDefect (-X) R C := PositiveHallDefect.mk (neg_sign h.sign)
      h.order_ge h.order_mod h.row_card h.col_card
      (by rw [neg_defect]; exact h.row_defect)
      (by rw [Matrix.transpose_neg,neg_defect]; exact h.col_defect)
    have hk : IsHadamard (-H) := And.intro (neg_sign hh.1) (by simp [hh.2])
    have dn : d (-X) (-H) = (n:Int)-2 := by simpa [d_sum] using hd
    apply oriented_order hm hk dn
    intro i c
    have eq : score (-X) i c = score X i c := by simp [score,neg_defect]
    rw [eq,ht.2,e,Matrix.neg_apply]; ring

theorem distance_options (a b : Fin n -> Bool) (r c : Equiv.Perm (Fin n))
    (h : PositiveHallDefect (signed (X.submatrix r c) a b) R C) :
    Or (And (n = 12) (minDist X = 10))
      (Or (minDist X = (n:Int)) (minDist X = (n:Int)+2)) := by
  rcases (hall_distance a b r c h).2.2.2 with lo|hi
  . let Y := signed (X.submatrix r c) a b
    have hs : distances Y = distances X := (sign_distances a b _).trans (distances_perm r c X)
    have hmin : minDist Y = (n:Int)-2 := by rw [minDist,hs]; exact lo
    cases h.distance_upper with | intro K hk =>
      cases (minDist_spec Y (Exists.intro K hk.1)).1 with | intro L hl =>
        have hn := order_twelve h hl.1 (hl.2.trans hmin)
        exact Or.inl (And.intro hn (by omega))
  exact Or.inr hi

end NearMiss.Levels.Tight
