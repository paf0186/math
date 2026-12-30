import TensorRepair.Excess
import NearMiss.Mark

open Matrix
open scoped BigOperators

namespace TensorRepair

def markInput : Matrix (Fin 8) (Fin 8) ℚ := fun i j => NearMiss.Mark.A i j

def markRepair : Matrix (Fin 8) (Fin 8) ℚ := fun i j => NearMiss.Mark.repaired i j

def columnCost {I : Type*} [Fintype I] (X Y : Matrix I I ℚ) (j : I) : ℚ :=
  ∑ i, (1 - X i j * Y i j) / 2

theorem signed_column_pair {I : Type*} [Fintype I] {X Y : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hY : ButsonTowers.IsSignMatrix Y)
    (j k : I) {s : ℚ} (hs : s = 1 ∨ s = -1) :
    s * ((Xᵀ * X) j k - (Yᵀ * Y) j k) ≤ 2 * (columnCost X Y j + columnCost X Y k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, columnCost, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases hs with a | a <;> rcases hX i j with b | b <;> rcases hX i k with c | c <;>
    rcases hY i j with d | d <;> rcases hY i k with e | e <;> norm_num [a,b,c,d,e]

def markDual : Matrix (Fin 8) (Fin 8) ℚ := fun i j =>
  if (i,j) = (1,5) then -(1/2) else
  if (i,j) = (0,2) ∨ (i,j) = (3,7) ∨ (i,j) = (4,6) then 1/2 else 0

theorem markInput_sign : ButsonTowers.IsSignMatrix markInput := by
  intro i j
  unfold markInput NearMiss.Mark.A NearMiss.Mark.unpack
  simp only [Matrix.of_apply]
  split <;> norm_num

theorem markRepair_hadamard : ButsonTowers.IsHadamard markRepair := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i j
    unfold markRepair NearMiss.Mark.repaired NearMiss.Mark.unpack
    simp only [Matrix.of_apply]
    split <;> norm_num
  · ext i j
    exact (by decide +kernel : ∀ i j, (markRepair * markRepairᵀ) i j =
      (order (Fin 8) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) i j) i j

theorem markRepair_distance : distance markInput markRepair = 7 := by decide +kernel

theorem markDual_certificate {Y : Matrix (Fin 8) (Fin 8) ℚ}
    (hY : ButsonTowers.IsSignMatrix Y) :
    7 + gramPairing markDual (Yᵀ * Y) ≤ distance markInput Y := by
  have h0 : (markInputᵀ * markInput) 0 2 = -4 := by decide +kernel
  have h1 : (markInputᵀ * markInput) 1 5 = 4 := by decide +kernel
  have h3 : (markInputᵀ * markInput) 3 7 = -4 := by decide +kernel
  have h4 : (markInputᵀ * markInput) 4 6 = -2 := by decide +kernel
  have p0 := signed_column_pair markInput_sign hY 0 2 (Or.inr (rfl : (-1 : ℚ) = -1))
  have p1 := signed_column_pair markInput_sign hY 1 5 (Or.inl (rfl : (1 : ℚ) = 1))
  have p3 := signed_column_pair markInput_sign hY 3 7 (Or.inr (rfl : (-1 : ℚ) = -1))
  have p4 := signed_column_pair markInput_sign hY 4 6 (Or.inr (rfl : (-1 : ℚ) = -1))
  rw [h0] at p0
  rw [h1] at p1
  rw [h3] at p3
  rw [h4] at p4
  have hd : distance markInput Y = ∑ j, columnCost markInput Y j := by
    exact Finset.sum_comm
  rw [hd]
  simp only [gramPairing, markDual, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num
  linarith

theorem mark_fractional_lower {Ω : Type*} [Fintype Ω]
    {Y : Ω → Matrix (Fin 8) (Fin 8) ℚ} {w : Ω → ℚ} (h : GramLaw Y w) :
    7 ≤ expectedDistance markInput Y w := by
  have hp := weakDual h markInput 0 markDual 7
    (fun z => by simpa [gramPairing] using markDual_certificate (h.sign z))
  have hz : gramPairing markDual (order (Fin 8) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) = 0 := by
    decide +kernel
  rw [hz] at hp
  simpa [gramPairing] using hp

theorem mark_tensor_distance {P : Type*} [Fintype P] [DecidableEq P]
    {B : Matrix P P ℚ} (hB : ButsonTowers.IsHadamard B)
    {H : Matrix (P × Fin 8) (P × Fin 8) ℚ} (hH : ButsonTowers.IsHadamard H) :
    7 * order P ^ 2 ≤ distance (tensor B markInput) H := by
  have hd := mark_fractional_lower (tile_law hB.1 hB.2.1 hH)
  rw [tile_expectedDistance] at hd
  have hp : 0 < order P := by exact_mod_cast hB.1
  exact (le_div_iff₀ (by positivity)).mp hd

end TensorRepair
