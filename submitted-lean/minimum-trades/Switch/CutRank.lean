module

public import Switch.Twenty
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace

/-! Rank of a rectangular trade at arbitrary order. -/

@[expose] public section
open Matrix Finset
namespace Switch.Twenty
variable {n : Nat} {H : Mat n} {R C : Finset (Fin n)}

/-- The real submatrix on the two sides, with the original index labels. -/
def realBlock (H : Mat n) (R C : Finset (Fin n)) : Matrix R C Real :=
  Matrix.of fun i j => (H i j : Real)

theorem block_gram (H : Mat n) (R C : Finset (Fin n)) (i j : R) :
    (realBlock H R C * (realBlock H R C).transpose) i j = (dot H i j C : Real) := by
  simp only [Matrix.mul_apply, transpose_apply, realBlock, of_apply, dot]
  rw [sum_coe_sort C (fun k => (H i k : Real) * H j k)]
  push_cast
  rfl

/-- In the projection formula the rows outside the cut contribute zero. -/
theorem Cut.block_mul (b : Cut H R C) (h : H.IsHadamard) :
    realBlock H R C * (realBlock H R C).transpose * realBlock H R C =
      HSMul.hSMul (n : Real) (realBlock H R C) := by
  ext i k
  have e : R.sum (fun j => dot H i j C * H j k) = (n : Int) * H i k := by
    calc
      _ = univ.sum (fun j => dot H i j C * H j k) := by
        apply sum_subset (subset_univ _)
        intro j _ hj
        rw [b i i.property j hj, zero_mul]
      _ = H i k * univ.sum (fun j => H i k * H j k * dot H i j C) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [<- mul_assoc, <- mul_assoc, (signs h i k).sq, one_mul, mul_comm]
      _ = _ := by rw [project h, ite_eq_left k.property, mul_comm]
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [block_gram]
  simp only [realBlock, of_apply]
  rw [sum_coe_sort R (fun j => (dot H i j C : Real) * H j k)]
  exact_mod_cast e

/-- The normalized Gram matrix projects onto the column space of the block.
Its trace counts the entries of the block divided by the order. -/
theorem Cut.rank (b : Cut H R C) (h : H.IsHadamard) (hn : 0 < n) :
    n * (realBlock H R C).rank = R.card * C.card := by
  let A := realBlock H R C
  let d := 1 / (n : Real)
  have dn : d * n = 1 := by
    unfold d
    rw [div_mul_eq_mul_div, one_mul, div_self (by positivity)]
  let B := HSMul.hSMul d A.transpose
  have fixA : A * B * A = A := by
    unfold B A
    rw [Matrix.mul_smul, Matrix.smul_mul, b.block_mul h, smul_smul, dn, one_smul]
  have proj : LinearMap.IsProj A.mulVecLin.range (A * B).mulVecLin := by
    constructor
    . intro x
      rw [mulVecLin_mul]
      exact LinearMap.mem_range_self _ _
    . intro x hx
      cases hx with
      | intro y hy =>
        rw [<- hy, <- LinearMap.comp_apply, <- mulVecLin_mul, fixA]
  have tr : (A * A.transpose).trace = (R.card : Real) * C.card := by
    simp [Matrix.trace, Matrix.diag_apply, A, block_gram, self_dot h]
  have t := proj.trace
  rw [trace_mulVecLin_eq, finrank_range_mulVecLin] at t
  unfold B at t
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, tr] at t
  have res : (n : Real) * A.rank = (R.card : Real) * C.card := by
    rw [<- t, <- mul_assoc, mul_comm (n : Real) d, dn, one_mul]
  exact_mod_cast res

end Switch.Twenty
