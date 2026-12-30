import TensorRepair.FourWords

open Matrix Finset
open scoped TensorRepair.Ascii

namespace TensorRepair.FourWords

theorem plus_involutive : forall i j : V, plus i (plus i j) = j := by decide
theorem plus_zero : forall i j : V, Iff (plus j i = 0) (i = j) := by decide
theorem plus_comm : forall i j : V, plus i j = plus j i := by decide
theorem plus_assoc : forall i j k : V, plus i (plus j k) = plus (plus i j) k := by decide +kernel

def shift (i : V) : Equiv.Perm V :=
  Equiv.mk (plus i) (plus i) (plus_involutive i) (plus_involutive i)

theorem gram_entry (p q : P) (i j : V) :
    (matrix * matrix^T) (p,i) (q,j) = (correlation p q (plus j i) : Rat) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,correlation, Int.cast_sum]
  apply sum_congr rfl
  intro a _
  rw [Int.cast_sum,<- Equiv.sum_comp (shift i) (fun k =>
    matrix (p,i) (a,k) * matrix^T (a,k) (q,j))]
  apply sum_congr rfl
  intro k _
  change (word p a (plus i (plus i k)) : Rat) * (word q a (plus j (plus i k)) : Rat) =
    ((word p a k * word q a (plus (plus j i) k) : Int) : Rat)
  rw [plus_involutive, plus_assoc, Int.cast_mul]

theorem hadamard : ButsonTowers.IsHadamard matrix := by
  refine ctor[by decide, ?_, ?_]
  . intro i j
    have e : forall p q k, word p q k = 1 \/ word p q k = -1 := by decide +kernel
    rcases e i.1 j.1 (plus i.2 j.2) with h|h <;> simp [matrix,h]
  ext i j
  cases i with | mk p i =>
  cases j with | mk q j =>
    rw [gram_entry,correlations,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [plus_zero,Fintype.card_prod,Prod.mk.injEq]

theorem column (p q : P) (j : V) :
    lineSum (tile J8_factor matrix p q) j = (total p q : Rat) := by
  unfold lineSum total
  rw [Int.cast_mul,same_factor,Int.cast_sum,mul_sum,<- Equiv.sum_comp (shift j)
    (fun i => J8_factor p q * (word p q i : Rat))]
  apply sum_congr rfl
  intro i _
  change J8_factor p q * (word p q (plus i j) : Rat) =
    J8_factor p q * (word p q (plus j i) : Rat)
  rw [plus_comm]

theorem row (p q : P) (i : V) :
    lineSum (tile J8_factor matrix p q)^T i = (total p q : Rat) := by
  rw [<- column p q i]
  unfold lineSum
  apply sum_congr rfl
  intro j _
  simp only [Matrix.transpose_apply,tile,matrix,Matrix.of_apply,plus_comm i j]

theorem cost : distance (tensor J8_factor J8) matrix = 3072 := by
  have e (p q : P) : distance J8 (tile J8_factor matrix p q) =
      (8:Rat) * ((8 - (total p q : Rat)) / 2) := by
    unfold distance
    have f (i : V) :
        (univ.sum fun j => (1 - J8 i j * tile J8_factor matrix p q i j) / 2) =
          (8 - (total p q : Rat)) / 2 := by
      rw [<- row p q i]
      simp [J8,lineSum,<- Finset.sum_div,Finset.sum_sub_distrib]
    simp_rw [f]
    simp
  rw [tile_distance]
  simp_rw [e]
  decide +kernel

end TensorRepair.FourWords
