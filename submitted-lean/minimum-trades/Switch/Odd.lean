module

public import Switch.Search

/-! Recovery of an unknown rectangle with an odd side. -/
@[expose] public section
open Finset Relation Matrix
namespace Switch.Repair
open Twenty

variable {n : Nat} {X : Mat n} {R C : Finset (Fin n)}

theorem turn_twice (X : Mat n) (R C) : turn (turn X R C) R C = X := by
  ext i j
  by_cases a : Membership.mem R i <;> by_cases b : Membership.mem C j <;> simp [turn,multiplier,a,b]

/-- Under the promise of odd width, this particular row set suffices. -/
theorem odd_row_set (h : Signs X) (g : (turn X R C).IsHadamard) (w : Not (Dvd.dvd 2 C.card))
    (i : Fin n) : (turn X (neighbours X i) C).IsHadamard := by
  rw [side_from_row g w]
  split
  . exact compl_rows h g
  . exact g

def shorter (X : Mat n) (i : Fin n) :=
  let U := neighbours X i
  if 2 * U.card < n then U else (compl U)

theorem small_row_set (g : (turn X R C).IsHadamard) (w : Not (Dvd.dvd 2 C.card))
    (r : 2 * R.card < n) (i : Fin n) : shorter X i = R := by
  unfold shorter
  rw [side_from_row g w i]
  by_cases a : Membership.mem R i
  . have z : Not (2 * (compl R).card < n) := by rw [card_compl,Fintype.card_fin]; omega
    simp [a,z]
  . simp [a,r]

theorem recover_original (g : X.IsHadamard) (w : Not (Dvd.dvd 2 C.card)) (v : Not (Dvd.dvd 2 R.card))
    (r : 2 * R.card < n) (c : 2 * C.card < n) (i p : Fin n) :
    let Y := turn X R C
    turn Y (shorter Y i) (shorter Y.transpose p) = X := by
  have f : (turn (turn X R C) R C).IsHadamard := by rwa [turn_twice]
  have t := f.transpose
  rw [transpose_turn (turn X R C)] at t
  dsimp only
  rw [small_row_set f w r,small_row_set t v c,turn_twice]

end Switch.Repair
