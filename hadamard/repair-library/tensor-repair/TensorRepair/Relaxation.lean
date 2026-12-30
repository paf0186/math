import ButsonTowers.ScalarFrame
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace TensorRepair

variable {P I Ω : Type*} [Fintype P] [Fintype I] [Fintype Ω]
variable [DecidableEq P] [DecidableEq I]

abbrev order (I : Type*) [Fintype I] : ℚ := Fintype.card I

def tensor (B : Matrix P P ℚ) (X : Matrix I I ℚ) : Matrix (P × I) (P × I) ℚ :=
  fun i j => B i.1 j.1 * X i.2 j.2

def tile (B : Matrix P P ℚ) (H : Matrix (P × I) (P × I) ℚ) (p q : P) :
    Matrix I I ℚ := fun i j => B p q * H (p, i) (q, j)

def distance (X Y : Matrix I I ℚ) : ℚ := ∑ i, ∑ j, (1 - X i j * Y i j) / 2

theorem distance_eq {X Y : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hY : ButsonTowers.IsSignMatrix Y) :
    distance X Y = ∑ i, ∑ j, if X i j ≠ Y i j then (1 : ℚ) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases hX i j with h | h <;> rcases hY i j with g | g <;> norm_num [h, g]

theorem distance_nonneg {X Y : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hY : ButsonTowers.IsSignMatrix Y) :
    0 ≤ distance X Y := by
  rw [distance_eq hX hY]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> norm_num

theorem sign_sq {x : ℚ} (hx : x = 1 ∨ x = -1) : x ^ 2 = 1 := by
  rcases hx with rfl | rfl <;> norm_num

theorem sign_mul {x y : ℚ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem columnGram {H : Matrix I I ℚ} (h : ButsonTowers.IsHadamard H) :
    Hᵀ * H = order I • (1 : Matrix I I ℚ) := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  have hl : H * ((order I)⁻¹ • Hᵀ) = 1 := by
    rw [Matrix.mul_smul, h.2.2, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hr := mul_eq_one_comm.mp hl
  rw [Matrix.smul_mul] at hr
  calc
    Hᵀ * H = order I • ((order I)⁻¹ • (Hᵀ * H)) := by
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    _ = _ := by rw [hr]

theorem tile_rowGram {B : Matrix P P ℚ} {H : Matrix (P × I) (P × I) ℚ}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H) (p : P) :
    ∑ q, tile B H p q * (tile B H p q)ᵀ =
      order (P × I) • (1 : Matrix I I ℚ) := by
  ext i j
  have h := congrArg (fun M : Matrix (P × I) (P × I) ℚ => M (p,i) (p,j)) hH.2.2
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq, true_and,
    Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.mul_apply, Matrix.transpose_apply, tile]
  rw [← h]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (B p q) ^ 2 * (H (p, i) (q, k) * H (p, j) (q, k)) := by ring
    _ = _ := by rw [sign_sq (hB p q), one_mul]

theorem tile_transpose (B : Matrix P P ℚ) (H : Matrix (P × I) (P × I) ℚ) (p q : P) :
    tile Bᵀ Hᵀ q p = (tile B H p q)ᵀ := rfl

theorem transpose_hadamard {H : Matrix I I ℚ} (h : ButsonTowers.IsHadamard H) :
    ButsonTowers.IsHadamard Hᵀ :=
  ⟨h.1, fun i j => h.2.1 j i, by rw [Matrix.transpose_transpose, columnGram h]⟩

theorem tile_columnGram {B : Matrix P P ℚ} {H : Matrix (P × I) (P × I) ℚ}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H) (q : P) :
    ∑ p, (tile B H p q)ᵀ * tile B H p q =
      order (P × I) • (1 : Matrix I I ℚ) := by
  simpa only [tile_transpose, Matrix.transpose_transpose] using
    tile_rowGram (B := Bᵀ) (fun i j => hB j i) (transpose_hadamard hH) q

theorem tile_distance (B : Matrix P P ℚ) (X : Matrix I I ℚ)
    (H : Matrix (P × I) (P × I) ℚ) :
    distance (tensor B X) H = ∑ p, ∑ q, distance X (tile B H p q) := by
  simp only [distance, Fintype.sum_prod_type, tensor, tile]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

structure GramLaw (Y : Ω → Matrix I I ℚ) (w : Ω → ℚ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  normalized : ∑ z, w z = 1
  sign : ∀ z, ButsonTowers.IsSignMatrix (Y z)
  row : ∑ z, w z • (Y z * (Y z)ᵀ) = order I • (1 : Matrix I I ℚ)
  column : ∑ z, w z • ((Y z)ᵀ * Y z) = order I • (1 : Matrix I I ℚ)

def expectedDistance (X : Matrix I I ℚ) (Y : Ω → Matrix I I ℚ) (w : Ω → ℚ) :
    ℚ := ∑ z, w z * distance X (Y z)

theorem tile_law {B : Matrix P P ℚ} {H : Matrix (P × I) (P × I) ℚ}
    (hP : 0 < Fintype.card P) (hB : ButsonTowers.IsSignMatrix B)
    (hH : ButsonTowers.IsHadamard H) :
    GramLaw (fun z : P × P => tile B H z.1 z.2) (fun _ => (order P ^ 2)⁻¹) := by
  have hn : order P ≠ 0 := by exact_mod_cast hP.ne'
  have hcard : order (P × I) = order P * order I := by simp [order, Fintype.card_prod]
  have hmean (a : Matrix I I ℚ) :
      ∑ _p : P, (order P ^ 2)⁻¹ • ((order P * order I) • a) = order I • a := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, Finset.card_univ]
    change order P • ((order P ^ 2)⁻¹ • ((order P * order I) • a)) = _
    simp only [smul_smul]
    congr 1
    field_simp
  constructor
  · intro z
    positivity
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow]
    change (order (P × P)) * (order P ^ 2)⁻¹ = _
    simp only [order, Fintype.card_prod, Nat.cast_mul]
    rw [← pow_two, mul_inv_cancel₀ (pow_ne_zero _ hn)]
  · intro z i j
    exact sign_mul (hB z.1 z.2) (hH.2.1 (z.1,i) (z.2,j))
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.smul_sum, tile_rowGram hB hH, hcard]
    simpa only [← Finset.smul_sum] using hmean (1 : Matrix I I ℚ)
  · rw [Fintype.sum_prod_type_right]
    simp only [← Finset.smul_sum, tile_columnGram hB hH, hcard]
    simpa only [← Finset.smul_sum] using hmean (1 : Matrix I I ℚ)

theorem tile_expectedDistance (B : Matrix P P ℚ) (X : Matrix I I ℚ)
    (H : Matrix (P × I) (P × I) ℚ) :
    expectedDistance X (fun z : P × P => tile B H z.1 z.2) (fun _ => (order P ^ 2)⁻¹) =
      distance (tensor B X) H / order P ^ 2 := by
  simp only [expectedDistance, ← Finset.mul_sum, tile_distance, Fintype.sum_prod_type]
  ring

def gramPairing (M N : Matrix I I ℚ) : ℚ := ∑ i, ∑ j, M i j * N i j

theorem expected_pairing (M : Matrix I I ℚ) (N : Ω → Matrix I I ℚ) (w : Ω → ℚ) :
    (∑ z, w z * gramPairing M (N z)) = gramPairing M (∑ z, w z • N z) := by
  simp only [gramPairing, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem weakDual {Y : Ω → Matrix I I ℚ} {w : Ω → ℚ}
    (h : GramLaw Y w) (X R C : Matrix I I ℚ) (lower : ℚ)
    (cert : ∀ z, lower + gramPairing R (Y z * (Y z)ᵀ) +
      gramPairing C ((Y z)ᵀ * Y z) ≤ distance X (Y z)) :
    lower + gramPairing R (order I • (1 : Matrix I I ℚ)) +
      gramPairing C (order I • (1 : Matrix I I ℚ)) ≤ expectedDistance X Y w := by
  have hs := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (cert z) (h.nonneg z)
  simp only [mul_add, Finset.sum_add_distrib] at hs
  rwa [← Finset.sum_mul, h.normalized, one_mul, expected_pairing, expected_pairing,
    h.row, h.column] at hs

end TensorRepair
