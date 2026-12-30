module

public import Levels.HallCensus.Unique
import Mathlib.Tactic

/-! Exact classification of the order twenty Hall inputs, conditional
only on the cited classification of Hadamard matrices at this order. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked
open _root_.Levels _root_.Levels.DistanceExamples

variable {X : M} {R C : Finset I}

def baseIndex (i : Fin 7) : Fin 3 := if i.val < 3 then 0 else if i.val < 6 then 1 else 2
def rootIndex (i : Fin 7) := ((roots (baseIndex i))[i.val % 3]?).getD 0
def Represents (X : M) (i : Fin 7) := Based X (H (baseIndex i)) (rootIndex i)

theorem numbered (b : Fin 3) (v : Nat) (hv : Membership.mem (roots b) v) :
    Exists fun i : Fin 7 => And (baseIndex i = b) (rootIndex i = v) := by
  have h : (roots b).toList.all (fun w => decide
      (Exists fun i : Fin 7 => And (baseIndex i = b) (rootIndex i = w))) = true := by
    fin_cases b <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h v (by simpa using hv))

theorem at_most_seven (hc : Classified) (h : PositiveHallDefect X R C) :
    Exists fun i => Represents X i := by
  cases reduce hc h with | intro b e =>
  cases e with | intro v hv =>
  cases numbered b v hv.1 with | intro i hi =>
    refine Exists.intro i ?_
    rw [Represents,hi.1,hi.2]
    exact hv.2

theorem classification (hc : Classified) (h : PositiveHallDefect X R C) :
    Exists fun k : Fin 7 => Equivalent (reps k) X := by
  choose f hf using fun k => at_most_seven hc (seven_classes.1 k).1
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have a := hf i
    rw [e] at a
    exact seven_classes.2 j i (Ne.symm ne) (unique a (hf j))
  cases at_most_seven hc h with | intro z hz =>
  cases (Finite.injective_iff_bijective.mp inj).2 z with | intro k hk =>
    rw [<- hk] at hz
    exact Exists.intro k (unique hz (hf k))

theorem exact_seven (hc : Classified) :
    And (forall k, And (PositiveHallDefect (reps k) (cut 20) (cut 20))
        (atDistance (reps k) 22))
      (And (forall i j, Ne i j -> Not (Equivalent (reps i) (reps j)))
        (forall X R C, PositiveHallDefect X R C -> Exists fun k => Equivalent (reps k) X)) :=
  And.intro seven_classes.1 (And.intro seven_classes.2 (fun _ _ _ => classification hc))

end NearMiss.Levels.HallCensus.Marked
