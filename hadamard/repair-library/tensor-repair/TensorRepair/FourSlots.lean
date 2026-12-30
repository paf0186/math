import TensorRepair.Ascii
import TensorRepair.Witness

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair

/-- Place A and the separate repair in the indicated slots, and use C in the other two. -/
def J8_fourTiles (flip : Bool) (a h z : Fin 4) : Matrix (Fin 8) (Fin 8) Rat :=
  if z = a then J8_innerA else if z = h then
    (if flip then J8_repair^T else J8_repair) else J8_innerC

private def walshFour (row z : Fin 4) : Rat :=
  if (row.val.testBit 0 && z.val.testBit 0) == (row.val.testBit 1 && z.val.testBit 1) then 1 else -1

/-- The mixed sum at shift one, using any nonzero Walsh row as its character. -/
def J8_fourMixed (flip : Bool) (a h row : Fin 4) : Matrix (Fin 8) (Fin 8) Rat :=
  sum z, walshFour row z #* (J8_fourTiles flip a h z *
    (J8_fourTiles flip a h (Fin.ofNat 4 (z.val ^^^ 1)))^T)

theorem J8_four_law (flip : Bool) :
    GramLaw (J8_fourTiles flip 0 3) (fun _ => 1 / 4) /\
      expectedDistance J8 (J8_fourTiles flip 0 3) (fun _ => 1 / 4) = 43 / 2 := by
  have hsignA := J8_twoTile_law.sign 0
  have hsignC := J8_twoTile_law.sign 1
  simp only [J8_twoTile, show (1 : Fin 2) <> 0 by decide, ite_false] at hsignA hsignC
  refine ctor[ctor[by intro z; norm_num, by norm_num, ?_, ?_, ?_], ?_]
  next =>
    intro z i j
    unfold J8_fourTiles
    split
    next =>
      exact hsignA i j
    next =>
      split
      next =>
        split
        next =>
          exact J8_repair_hadamard.2.1 j i
        next =>
          exact J8_repair_hadamard.2.1 i j
      next =>
        exact hsignC i j
  next =>
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (by decide +kernel : forall (f : Bool) (i j : Fin 8),
      (sum z, (1 / 4 : Rat) * (J8_fourTiles f 0 3 z * (J8_fourTiles f 0 3 z)^T) i j) =
        order (Fin 8) * (1 : Matrix (Fin 8) (Fin 8) Rat) i j) flip i j
  next =>
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (by decide +kernel : forall (f : Bool) (i j : Fin 8),
      (sum z, (1 / 4 : Rat) * ((J8_fourTiles f 0 3 z)^T * J8_fourTiles f 0 3 z) i j) =
        order (Fin 8) * (1 : Matrix (Fin 8) (Fin 8) Rat) i j) flip i j
  next =>
    exact (by decide +kernel : forall f : Bool,
      expectedDistance J8 (J8_fourTiles f 0 3) (fun _ => 1 / 4) = 43 / 2) flip

theorem J8_four_translation_obstruction (flip : Bool) (a h row : Fin 4)
    (hah : a <> h) (hr : row <> 0) : J8_fourMixed flip a h row 2 6 <> 0 := by
  exact (by decide +kernel : forall (f : Bool) (a h r : Fin 4),
    a <> h -> r <> 0 -> J8_fourMixed f a h r 2 6 <> 0) flip a h row hah hr

theorem J8_four_translation_entry : J8_fourMixed false 0 3 1 0 5 = -8 := by
  decide +kernel

end TensorRepair
