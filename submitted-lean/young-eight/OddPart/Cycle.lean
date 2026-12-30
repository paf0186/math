module
/- Adapted from Harshit Verma, arXiv:2612.27940, Section 3,
   anc/lean/OddPart/Cycle.lean. Ported to Lean 4.38.0-rc2. -/
public import OddPart.Tensor
@[expose] public section

/-! The cycle calculation in integer matrices, without Fourier transforms. -/
namespace OddPart
open Matrix
open scoped Kronecker

variable {n : Nat} [NeZero n]

def shift (a : Fin n) : Sq (Fin n) := Matrix.of fun x y => if y - x = a then 1 else 0

theorem sh_mul (a b : Fin n) : shift a * shift b = shift (a+b) := by
  ext x y
  simp only [Matrix.mul_apply, shift, Matrix.of_apply, sub_eq_iff_eq_add,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [add_left_comm, add_assoc]

theorem sh_tr (a : Fin n) : (shift a)^T = shift (-a) := by
  ext x y
  simp only [shift, transpose_apply, Matrix.of_apply]
  rw [<- neg_sub y x]; simp only [neg_eq_iff_eq_neg]

theorem sh_zero : shift (0 : Fin n) = 1 := by
  ext x y
  simp only [shift, Matrix.of_apply, Matrix.one_apply, sub_eq_zero, eq_comm]

theorem sh_comm (a b : Fin n) : shift a * shift b = shift b * shift a := by
  rw [sh_mul, sh_mul, add_comm]


abbrev Cycle (a : Nat) := Fin (2*a+1)
abbrev Family.Full (I : Type) (a : Nat) := Sq (Prod I (Cycle a))

end OddPart
