module

public import Levels.Twenty.Exclude
public import Levels.Twelve
public import Levels.DistanceExamples

/-! The exact order twenty Hall distance, without classifying Hadamard
matrices or enumerating the positive Hall representatives. -/
@[expose] public section
namespace NearMiss.Levels.Twenty
open Finset Cutoff Tight _root_.Levels

variable {X H : Mat 20} {R C : Finset (Fin 20)}

theorem exclude (h : PositiveHallDefect X R C) (hh : IsHadamard H) :
    Ne (d X H) 20 := by
  intro hd
  cases hall_scores h
  rename_i t ht
  rcases ht.1 with e|e
  . apply Candidate.impossible (Candidate.mk h hh hd ?_)
    intro i c
    simpa [e] using ht.2 i c
  have hm : PositiveHallDefect (-X) R C := PositiveHallDefect.mk (neg_sign h.sign)
    h.order_ge h.order_mod h.row_card h.col_card
    (by rw [neg_defect]; exact h.row_defect)
    (by rw [Matrix.transpose_neg,neg_defect]; exact h.col_defect)
  have hk : IsHadamard (-H) := And.intro (neg_sign hh.1) (by simp [hh.2])
  have dn : d (-X) (-H) = 20 := by simpa [d_sum] using hd
  apply Candidate.impossible (Candidate.mk hm hk dn ?_)
  intro i c
  have eq : score (-X) i c = score X i c := by simp [score,neg_defect]
  rw [eq,ht.2,e,Matrix.neg_apply]
  ring

theorem all_twenty (h : PositiveHallDefect X R C) : atDistance X 22 := by
  cases h.distance_upper
  rename_i K hk
  apply distance_of_witness hk.1 (le_of_eq hk.2)
  intro Y hy
  have lo := hall_lower h hy
  have parity := h.distance_even hy
  have ha : Ne (d X Y) ((20:Int)-2) := fun a => by
    exact (by decide : Ne (20:Nat) 12) (order_twelve h hy a)
  have hb := exclude h hy
  omega

theorem signed_twenty (a b : Fin 20 -> Bool) (r c : Equiv.Perm (Fin 20))
    (h : PositiveHallDefect (signed (X.submatrix r c) a b) R C) : atDistance X 22 := by
  let Y := signed (X.submatrix r c) a b
  have hs : distances Y = distances X := (sign_distances a b _).trans (distances_perm r c X)
  have e : And (Membership.mem (distances Y) 22) (minDist Y = 22) := all_twenty h
  unfold minDist at e
  rw [hs] at e
  exact And.intro e.1 e.2

theorem nearest20 : minDist DistanceExamples.X20 = 22 :=
  (all_twenty DistanceExamples.defect20).2

end NearMiss.Levels.Twenty
