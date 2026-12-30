import TensorRepair.Ascii
import TensorRepair.Witness
import Mathlib.Basic.Complex.Basic

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair

theorem J8_circulant_profiles (i j : Fin 8) :
    (J8_innerA * J8_innerA^T) i j =
      (if i = j \/ (j.val + 8 - i.val) % 8 = 4 then 8 else 0) /\
    (J8_innerC * J8_innerC^T) i j =
      (if i = j then 8 else if (j.val + 8 - i.val) % 8 = 4 then -4 else 0) := by
  exact (by decide +kernel : forall i j : Fin 8,
    (J8_innerA * J8_innerA^T) i j =
      (if i = j \/ (j.val + 8 - i.val) % 8 = 4 then 8 else 0) /\
    (J8_innerC * J8_innerC^T) i j =
      (if i = j then 8 else if (j.val + 8 - i.val) % 8 = 4 then -4 else 0)) i j

theorem J8_circulant_line_sums (i : Fin 8) :
    lineSum J8_innerA i = 4 /\ lineSum J8_innerA^T i = 4 /\
    lineSum J8_innerC i = 2 /\ lineSum J8_innerC^T i = 2 := by
  exact (by decide +kernel : forall i : Fin 8,
    lineSum J8_innerA i = 4 /\ lineSum J8_innerA^T i = 4 /\
    lineSum J8_innerC i = 2 /\ lineSum J8_innerC^T i = 2) i

def walshEight : Matrix (Fin 8) (Fin 8) Rat := fun i j =>
  (-1) ^ (sum b : Fin 3, if i.val.testBit b.val && j.val.testBit b.val then 1 else 0 : Nat)

theorem J8_repair_walsh (i j : Fin 8) :
    J8_repair i j = (if i = 0 then 1 else -1) * (if j = 0 then -1 else 1) * walshEight i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem J8_repair_line_sums (i : Fin 8) :
    lineSum J8_repair^T i = if i = 0 then 6 else 2 := by
  exact (by decide +kernel : forall i : Fin 8, lineSum J8_repair^T i = if i = 0 then 6 else 2) i

theorem J8_design_color_counts :
    (Finset.univ.filter (fun p : Fin 12 >< Fin 12 => J8_outerA p.1 p.2 <> 0)).card = 48 /\
    (Finset.univ.filter (fun p : Fin 12 >< Fin 12 => J8_outerC p.1 p.2 <> 0)).card = 96 := by
  decide +kernel

theorem J8_tensor_repair_savings :
    distance (tensor J8_factor J8) (tensor J8_factor J8_repair) -
      distance (tensor J8_factor J8) J8_mixed = 96 := by
  rw [tensor_distance J8_factor_hadamard.2.1, J8_repair_cost, J8_mixed_distance]
  norm_num [order]

def designWords {R : Type*} [Ring R] (x y : R) : Matrix (Fin 4) (Fin 3) R :=
  !![x, y, y; -x, y, y; -y, x, y; -y, x, y]

/-- Periodic correlations of the four length-three words in the order-twelve design. -/
theorem designWords_correlation {R : Type*} [CommRing R] (x y : R) (s : Fin 3) :
    (sum a, sum j, designWords x y a j * designWords x y a (j + s)) =
      if s = 0 then 4 * x ^ 2 + 8 * y ^ 2 else 0 := by
  fin_cases s <;> simp [designWords, Fin.sum_univ_succ] <;> ring

section Realification

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def quaternaryFromTiles (A C : Matrix I I Real) : Matrix I I Complex :=
  fun i j => ((A i j + C i j) / 2 : Real) + Complex.I * ((A i j - C i j) / 2 : Real)

noncomputable def standardRealification (M : Matrix I I Complex) : Matrix (Fin 2 >< I) (Fin 2 >< I) Real :=
  fun i j =>
    if i.1 = j.1 then (M i.2 j.2).re else
      if i.1 = 0 then -(M i.2 j.2).im else (M i.2 j.2).im

private def realificationBasis : Matrix (Fin 2 >< I) (Fin 2 >< I) Real :=
  fun i j => if i.2 = j.2 then if i.1 = 1 /\ j.1 = 0 then -1 else 1 else 0

/-- In Cohn and Turyn doubling, combine the block columns of the standard
realification and negate the second block row to obtain the sign blocks.
See Heikoop et al., Bulletin of the ICA 90, pp. 50 to 51. -/
theorem two_tile_realification (A C : Matrix I I Real) (p q : Fin 2) (i j : I) :
    (if p = 0 then (1 : Real) else -1) *
        ((standardRealification (quaternaryFromTiles A C) *
          realificationBasis : Matrix (Fin 2 >< I) (Fin 2 >< I) Real) (p, i) (q, j)) =
      if p = q then (if p = 0 then A i j else -A i j) else C i j := by
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      standardRealification, realificationBasis, quaternaryFromTiles,
      Complex.mul_re, Complex.mul_im, mul_ite] <;> ring

end Realification

end TensorRepair
