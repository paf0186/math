module

public import NearMiss.Defs
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-! Row and column identities for square sign matrices. -/

public section
namespace NearMiss

open Finset

variable {n : Nat} {X Y : Mat n}

theorem IsSign.transpose (hX : IsSign X) : IsSign X.transpose :=
  fun i j => hX j i

theorem rowDot_eq_mul (X : Mat n) (i j : Fin n) :
    rowDot X i j = (X * X.transpose) i j := by
  rw [Matrix.mul_apply]
  rfl

theorem rowDot_comm (X : Mat n) (i j : Fin n) :
    rowDot X i j = rowDot X j i := by
  unfold rowDot
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem IsSign.rowDot_self (hX : IsSign X) (i : Fin n) :
    rowDot X i i = n := by
  have h (c : Fin n) : X i c * X i c = 1 := by
    rcases hX i c with hc | hc <;> simp [hc]
  simp [rowDot, h]

theorem IsHadamard.rowDot_eq (hY : IsHadamard Y) (i j : Fin n) :
    rowDot Y i j = if i = j then (n : Int) else 0 := by
  rw [rowDot_eq_mul, hY.2]
  by_cases h : i = j <;> simp [h]

/-- The row identity also gives the column identity. The empty matrix
is handled separately since its order is not regular in the integers. -/
theorem IsHadamard.transpose_mul (hY : IsHadamard Y) :
    Y.transpose * Y = HSMul.hSMul (n : Int) (1 : Mat n) := by
  by_cases hn : n = 0
  case pos =>
    subst n
    exact Subsingleton.elim _ _
  have hm : Matrix.IsHadamard Y := by
    apply Matrix.IsHadamard.of_mul_conjTranspose
    case hentry =>
      intro i j
      rcases hY.1 i j with h | h <;> simp [h, Unitary.mem_iff]
    case hmul =>
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using hY.2
    case hcard =>
      apply IsRegular.of_ne_zero
      simp [hn]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
    hm.conjTranspose_mul

theorem IsHadamard.transpose (hY : IsHadamard Y) : IsHadamard Y.transpose :=
  And.intro hY.1.transpose (by rw [Matrix.transpose_transpose]; exact hY.transpose_mul)

theorem k_nonneg (X Y : Mat n) (i : Fin n) : 0 <= k X Y i :=
  Int.natCast_nonneg _

theorem d_nonneg (X Y : Mat n) : 0 <= d X Y :=
  sum_nonneg fun i _ => k_nonneg X Y i

/-- Separate the diagonal before exchanging or reindexing the two sums. -/
theorem offDiag_eq (f : Fin n -> Fin n -> Int) :
    offDiag f = (univ.sum fun i => univ.sum (f i)) - univ.sum (fun i => f i i) := by
  simp only [offDiag, sum_erase_eq_sub (mem_univ _), sum_sub_distrib]

/-- A sign row has squared length n, so the diagonal contributes zero. -/
theorem E_eq_gramError (hX : IsSign X) : E X = gramError X := by
  unfold E offDiag gramError
  apply sum_congr rfl
  intro i _
  have hdiag : (X * X.transpose) i i = (n : Int) := by
    rw [<- rowDot_eq_mul, hX.rowDot_self]
  rw [<- sum_erase_add _ _ (mem_univ i)]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, hdiag, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  apply sum_congr rfl
  intro j hj
  have hij := (mem_erase.mp hj).1.symm
  simp [rowDot_eq_mul, hij]

end NearMiss
