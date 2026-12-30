module

public import Levels.Matching
import Mathlib.Tactic.Linarith

/-! The rectangle of Mark, aiXiv 2611.03103, Proposition 2.4, at order eight. -/
@[expose] public section
namespace NearMiss.Levels
open Finset Cutoff
def square : Mat 8 := reverseRect Eight.H {0,1} {0,2}

theorem square_sign : IsSign square := Eight.hadamard.1.reverseRect _ _

theorem square_energy : E square = 16 * 8 := by decide +kernel

def value (Y : Mat 8) (i j : Fin 8) : Int := defect Y i j

theorem square_axes : And (homogeneous square) (homogeneous square.transpose) := by
  have ax (Y : Mat 8) (h : forall i j, Dvd.dvd 4 (value Y i j)) : homogeneous Y := h
  exact And.intro (ax _ (by decide +kernel)) (ax _ (by decide +kernel))

theorem square_far (H : Mat 8) (hh : IsHadamard H) : 4 <= d square H := by
  have a := abs_rowDot_le square_sign hh (show Ne (0:Fin 8) 4 by decide)
  have b := abs_rowDot_le square_sign hh (show Ne (1:Fin 8) 5 by decide)
  rw [show |rowDot square 0 4| = 4 by decide +kernel] at a
  rw [show |rowDot square 1 5| = 4 by decide +kernel] at b
  have h : ({0,1,4,5} : Finset (Fin 8)).sum (k square H) <= d square H :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => k_nonneg square H i
  simp [show Ne (0:Fin 8) 1 by decide,show Ne (0:Fin 8) 4 by decide,
    show Ne (0:Fin 8) 5 by decide,show Ne (1:Fin 8) 4 by decide,
    show Ne (1:Fin 8) 5 by decide,show Ne (4:Fin 8) 5 by decide] at h
  omega

theorem order_eight_boundary :
    And (IsSign square) (And (E square = 16 * 8)
      (And (And (homogeneous square) (homogeneous square.transpose))
        (And (Not (Perfect square)) (And (Not (Perfect square.transpose))
          (And (d square Eight.H = 4) (minDist square = 4)))))) := by
  have hd : d square Eight.H = 4 := by decide +kernel
  have hm := minDist_spec square (Exists.intro _ Eight.hadamard)
  refine And.intro square_sign (And.intro square_energy (And.intro square_axes
    (And.intro ?_ (And.intro ?_ (And.intro hd ?_)))))
  . intro hp
    have := hp.far square_sign Eight.hadamard
    omega
  . intro hp
    have := hp.far square_sign.transpose Eight.hadamard.transpose
    rw [show d square.transpose Eight.H.transpose = 4 by decide +kernel] at this
    contradiction
  . apply le_antisymm (hm.2 (Exists.intro _ (And.intro Eight.hadamard hd)))
    cases hm.1 with | intro H hH =>
      rw [<- hH.2]
      exact square_far H hH.1

end NearMiss.Levels
