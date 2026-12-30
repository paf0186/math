import ListRepair.Coverage

open Matrix
open scoped BigOperators

namespace ListRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

def energy (D : Matrix I I ℚ) : ℚ := ∑ i, ∑ j, D i j ^ 2

theorem vector_parseval {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) (v : I → ℚ) :
    ∑ i, ((H *ᵥ v) i) ^ 2 = order I * ∑ i, v i ^ 2 := by
  have hh := Matrix.dotProduct_transpose_mulVec H v (H *ᵥ v)
  rw [Matrix.mulVec_mulVec, columnGram hH, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul] at hh
  calc
    _ = ∑ i, v i * (order I * v i) := by simpa only [pow_two] using hh.symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem scoreEnergy {X H D : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (hx : X = H + D + D) (v : I → ℚ) :
    ∑ i, ((X *ᵥ v) i) ^ 2 ≤ (2 * order I + 8 * energy D) * ∑ i, v i ^ 2 := by
  have hbound :
      ∑ i, ((D *ᵥ v) i) ^ 2 ≤ energy D * ∑ i, v i ^ 2 := by
    rw [energy, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D i) v
  calc
    _ ≤ ∑ i, (2 * ((H *ᵥ v) i) ^ 2 + 8 * ((D *ᵥ v) i) ^ 2) := by
      rw [hx, Matrix.add_mulVec, Matrix.add_mulVec]
      exact Finset.sum_le_sum fun i _ => by
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg ((H *ᵥ v) i - 2 * (D *ᵥ v) i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, vector_parseval hH]
      linarith [mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℚ) ≤ 8)]

theorem energyDifference {X H : Matrix I I ℚ} (hx : ButsonTowers.IsSignMatrix X) :
    energy (difference X H) = size (fun i j => X i j ≠ H i j) := by
  simp only [energy, size, rowCount]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← sq_abs, difference_abs hx]
  by_cases h : X i j ≠ H i j <;> simp [indicator, h]

theorem scoreEnergy_rows {X H D : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (hx : X = H + D + D) (k : I) :
    ∑ i, (X * Dᵀ) i k ^ 2 ≤
      (2 * order I + 8 * energy D) * ∑ j, D k j ^ 2 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    using scoreEnergy hH hx (D k)

theorem gramEnergy {X H D : Matrix I I ℚ} (hH : ButsonTowers.IsHadamard H)
    (hx : X = H + D + D) :
    energy (gramError X) ≤ 8 * (3 * order I + 8 * energy D) * energy D := by
  have hDH : energy (D * Hᵀ) = order I * energy D := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_comm]
      using vector_parseval hH (D i)
  have hXD : energy (X * Dᵀ) ≤ (2 * order I + 8 * energy D) * energy D := by
    conv_lhs => unfold energy; rw [Finset.sum_comm]
    change _ ≤ (2 * order I + 8 * energy D) * (∑ k, ∑ j, D k j ^ 2)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => scoreEnergy_rows hH hx k
  have hs : energy (gramError X) ≤ 8 * energy (D * Hᵀ) + 8 * energy (X * Dᵀ) := by
    rw [gramError_eq hH hx, add_mul, mul_add]
    simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    simp only [Matrix.add_apply]
    nlinarith [sq_nonneg ((D * Hᵀ) i j - (X * Dᵀ) i j)]
  rw [hDH] at hs
  nlinarith only [hs, mul_le_mul_of_nonneg_left hXD (by norm_num : (0 : ℚ) ≤ 8)]

end ListRepair
