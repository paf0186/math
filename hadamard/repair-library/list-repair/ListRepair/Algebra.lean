import ButsonTowers.ScalarFrame
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace ListRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev order (I : Type*) [Fintype I] : ℚ := Fintype.card I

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

def gramError (X : Matrix I I ℚ) : Matrix I I ℚ :=
  X * Xᵀ - order I • (1 : Matrix I I ℚ)

theorem gramError_eq {X H D : Matrix I I ℚ} (h : ButsonTowers.IsHadamard H)
    (hx : X = H + D + D) :
    gramError X = (D + D) * Hᵀ + X * (Dᵀ + Dᵀ) := by
  unfold gramError
  rw [← h.2.2]
  have ht : Xᵀ = Hᵀ + Dᵀ + Dᵀ := by
    simpa only [Matrix.transpose_add] using congrArg Matrix.transpose hx
  have hd : X - H = D + D := by rw [hx]; abel
  have hdt : Xᵀ - Hᵀ = Dᵀ + Dᵀ := by rw [ht]; abel
  calc
    X * Xᵀ - H * Hᵀ =
        (X - H) * Hᵀ + X * (Xᵀ - Hᵀ) := by noncomm_ring
    _ = _ := by rw [hd, hdt]

theorem cubicIdentity {X H D : Matrix I I ℚ} (h : ButsonTowers.IsHadamard H)
    (hx : X = H + D + D) :
    gramError X * X =
      (2 * order I) • D + (2 : ℚ) • (X * Dᵀ * X) + (4 : ℚ) • (D * Hᵀ * D) := by
  rw [gramError_eq h hx]
  have hn := columnGram h
  have hscale : D * (Hᵀ * H) = order I • D := by rw [hn, Matrix.mul_smul, Matrix.mul_one]
  have hd : (D + D) * Hᵀ * X =
      (D * (Hᵀ * H) + D * (Hᵀ * H)) +
      ((D * Hᵀ * D + D * Hᵀ * D) + (D * Hᵀ * D + D * Hᵀ * D)) := by
    rw [hx]
    noncomm_ring
  rw [add_mul, hd, hscale]
  have ht : X * (Dᵀ + Dᵀ) * X = X * Dᵀ * X + X * Dᵀ * X := by noncomm_ring
  rw [ht]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

def rowLoad (D : Matrix I I ℚ) (i : I) : ℚ := ∑ j, |D i j|

def colLoad (D : Matrix I I ℚ) (j : I) : ℚ := ∑ i, |D i j|

theorem remainingTerm_le {H D : Matrix I I ℚ} (hH : ButsonTowers.IsSignMatrix H)
    (i j : I) : |(D * Hᵀ * D) i j| ≤ rowLoad D i * colLoad D j := by
  have hb (k : I) : |(D * Hᵀ) i k| ≤ rowLoad D i := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    apply Finset.sum_le_sum
    intro l _
    have hs : |H k l| = 1 := by rcases hH k l with e | e <;> simp [e]
    rw [abs_mul, Matrix.transpose_apply, hs, mul_one]
  rw [Matrix.mul_apply]
  calc
    |∑ k, (D * Hᵀ) i k * D k j| ≤ ∑ k, |(D * Hᵀ) i k * D k j| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ k, rowLoad D i * |D k j| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb k) (abs_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

def predictsEdit (n x score : ℚ) : Prop := n / 2 < x * score

theorem rounding {n x d score remainder err : ℚ} (hn : 0 < n)
    (hx : x = 1 ∨ x = -1) (hd : d = 0 ∨ d = x)
    (he : |err| ≤ n / 8) (hs : score = n * d + 2 * remainder + err)
    (hr : |remainder| < n / 8) : predictsEdit n x score ↔ d ≠ 0 := by
  rw [abs_le] at he
  rw [abs_lt] at hr
  rcases hx with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp [predictsEdit] at * <;> linarith [he.1, he.2, hr.1, hr.2]

theorem cubicRounding {X H D E : Matrix I I ℚ}
    (h : ButsonTowers.IsHadamard H) (hs : ButsonTowers.IsSignMatrix X)
    (hx : X = H + D + D)
    (hd : ∀ i j, D i j = 0 ∨ D i j = X i j)
    (he : ∀ i j, |(X * Dᵀ * X) i j - E i j| ≤ order I / 8)
    (i j : I) (hload : rowLoad D i * colLoad D j < order I / 8) :
    predictsEdit (order I) (X i j) ((gramError X * X) i j / 2 - E i j) ↔ D i j ≠ 0 := by
  have hn : 0 < order I := by exact_mod_cast h.1
  have hc := congrArg (fun M : Matrix I I ℚ => M i j) (cubicIdentity h hx)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc
  apply rounding hn (hs i j) (hd i j) (he i j) _ ((remainingTerm_le h.2.1 i j).trans_lt hload)
  change (gramError X * X) i j = _ at hc
  linarith

def difference (X H : Matrix I I ℚ) : Matrix I I ℚ :=
  fun i j => if X i j = H i j then 0 else X i j

omit [Fintype I] in
theorem split_difference {X H : Matrix I I ℚ} (hx : ButsonTowers.IsSignMatrix X)
    (hh : ButsonTowers.IsSignMatrix H) :
    X = H + difference X H + difference X H := by
  ext i j
  simp only [Matrix.add_apply, difference]
  rcases hx i j with h | h <;> rcases hh i j with g | g <;> norm_num [h, g]

theorem estimateSum (X H : Matrix I I ℚ) (i j : I) :
    (X * (difference X H)ᵀ * X) i j =
      ∑ p : I × I, if X p.1 p.2 = H p.1 p.2 then 0 else
        X i p.2 * X p.1 p.2 * X p.1 j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, difference, Finset.sum_mul,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp_all

end ListRepair
