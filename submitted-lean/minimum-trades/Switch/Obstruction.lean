module

public import Switch.Repair
public import Switch.Separate

/-! The obstruction from five rows is sharp. -/
@[expose] public section
open Matrix Finset
namespace Switch.Repair
open Twenty

def damaged := unpack 8 #[0, 171, 207, 100, 244, 90, 60, 150]

def threeTurns (X : Mat 8) :=
  turn (turn (turn X {1,2} {0}) {2,3} {1}) {4} {2}

def firstFive (i : Fin 5) : Fin 8 := Fin.ofNat 8 i.val

theorem first_five :
    forall i j, Ne i j -> Ne (firstFive i) (firstFive j) /\
      Ne (dot damaged (firstFive i) (firstFive j) univ) 0 := by
  decide +kernel

theorem needs_three :
    Signs damaged /\
    (forall i j, Ne i j -> Ne (firstFive i) (firstFive j) /\
      Ne (dot damaged (firstFive i) (firstFive j) univ) 0) /\
    (threeTurns damaged).IsHadamard /\
    forall R C S T, Not (turn (turn damaged R C) S T).IsHadamard := by
  have s : Signs damaged := unpack_sign _ _
  refine And.intro s (And.intro first_five (And.intro ?_ (no_two damaged firstFive first_five)))
  have t : Signs (threeTurns damaged) := turn_sign (turn_sign (turn_sign s _ _) _ _) _ _
  apply had_of_dot t
  decide +kernel

end Switch.Repair
