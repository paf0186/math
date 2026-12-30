module

public import Levels.HallLower

/-! Signed permutations preserve every attainable labelled distance. -/
@[expose] public section
namespace NearMiss.Levels
open Cutoff Finset
open _root_.Levels _root_.Levels.Hall
variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)}

def signed (X : Mat n) (a b : Fin n -> Bool) : Mat n :=
  Matrix.of fun i j => if a i = b j then X i j else -X i j

variable (a b : Fin n -> Bool)

theorem sign_twice (X : Mat n) : signed (signed X a b) a b = X := by
  ext i j
  by_cases he : a i = b j <;> simp [signed,he]

theorem sign_ok (hx : IsSign X) : IsSign (signed X a b) := by
  intro i j
  by_cases he : a i = b j <;> rcases hx i j with h|h <;> simp [signed,he,h]

theorem sign_energy (X : Mat n) : E (signed X a b) = E X := by
  have dot (i j : Fin n) : rowDot (signed X a b) i j =
      if a i = a j then rowDot X i j else -rowDot X i j := by
    unfold rowDot
    split <;> rename_i h
    . apply sum_congr rfl
      intro k _
      by_cases he : a j = b k <;> simp [signed,h,he]
    rw [<- sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    cases hi : a i <;> cases hj : a j <;> cases hk : b k <;>
      simp_all [signed]
  have sq (i j : Fin n) : rowDot (signed X a b) i j ^ 2 = rowDot X i j ^ 2 := by
    rw [dot]; split <;> simp
  simp only [E,sq]

theorem sign_d (X H : Mat n) : d (signed X a b) (signed H a b) = d X H := by
  rw [d_sum,d_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases he : a i = b j <;> simp [signed,he]

theorem sign_hadamard (hh : IsHadamard H) : IsHadamard (signed H a b) := by
  apply (zero_iff (sign_ok a b hh.1)).mp
  rw [sign_energy]
  exact (zero_iff hh.1).mpr hh

theorem sign_distances (X : Mat n) : distances (signed X a b) = distances X := by
  ext t
  constructor
  . intro h
    cases h with | intro K hk =>
      refine Exists.intro (signed K a b) (And.intro (sign_hadamard a b hk.1) ?_)
      have he := sign_d a b (signed X a b) K
      rw [sign_twice] at he
      exact he.trans hk.2
  intro h
  cases h with | intro K hk =>
    exact Exists.intro (signed K a b)
      (And.intro (sign_hadamard a b hk.1) ((sign_d a b X K).trans hk.2))

theorem hall_distance (r c : Equiv.Perm (Fin n))
    (h : PositiveHallDefect (signed (X.submatrix r c) a b) R C) :
    And (FromOrrick (signed (X.submatrix r c) a b) R C)
      (And (E X = 32*((n:Int)-4))
        (And (Exists fun K => And (IsHadamard K) (d X K = (n:Int)+2))
          (Or (minDist X = (n:Int)-2)
            (Or (minDist X = (n:Int)) (minDist X = (n:Int)+2))))) := by
  have he := energy h
  rw [sign_energy,E_perm] at he
  let Y := signed (X.submatrix r c) a b
  have hs : distances Y = distances X := (sign_distances a b _).trans (distances_perm r c X)
  have hu : Membership.mem (distances Y) ((n:Int)+2) := h.distance_upper
  have hp := hu
  rw [hs] at hp
  refine And.intro (to_orrick h) (And.intro he (And.intro hp ?_))
  have hm : minDist X = minDist Y := by rw [minDist,minDist,hs]
  rw [hm]
  cases h.distance_upper with | intro K hk =>
    have hmin := minDist_spec Y (Exists.intro K hk.1)
    have hb := hmin.2 hu
    cases hmin.1 with | intro L hl =>
      have hw := hall_lower h hl.1
      have hd := h.distance_even hl.1
      have hn := h.order_mod
      rw [hl.2] at hw hd
      omega

end NearMiss.Levels
