import TensorRepair.Lifts

open Matrix
open scoped BigOperators

namespace TensorRepair

variable {I : Type} [Fintype I] [DecidableEq I]

def repairCosts (X : Matrix I I ℚ) : Set ℝ :=
  {c | ∃ Y : Matrix I I ℚ, ButsonTowers.IsHadamard Y ∧ c = (distance X Y : ℚ)}

def stabilizedCosts (X : Matrix I I ℚ) : Set ℝ :=
  {c | ∃ (t : ℕ) (B : Matrix (Fin t) (Fin t) ℚ)
      (H : Matrix (Fin t × I) (Fin t × I) ℚ),
    ButsonTowers.IsHadamard B ∧ ButsonTowers.IsHadamard H ∧
      c = (distance (tensor B X) H / order (Fin t) ^ 2 : ℚ)}

def fractionalCosts (X : Matrix I I ℚ) : Set ℝ :=
  {c | ∃ (Ω : Type) (inst : Fintype Ω) (Y : Ω → Matrix I I ℚ) (w : Ω → ℚ),
    GramLaw Y w ∧ c = (expectedDistance X Y w : ℚ)}

theorem stabilized_subset_fractional (X : Matrix I I ℚ) :
    stabilizedCosts X ⊆ fractionalCosts X := by
  rintro c ⟨t, B, H, hB, hH, rfl⟩
  refine ⟨Fin t × Fin t, inferInstance, fun z => tile B H z.1 z.2,
    fun _ => (order (Fin t) ^ 2)⁻¹, tile_law hB.1 hB.2.1 hH, ?_⟩
  rw [tile_expectedDistance]

theorem repair_subset_stabilized (X : Matrix I I ℚ) : repairCosts X ⊆ stabilizedCosts X := by
  rintro c ⟨Y, hY, rfl⟩
  let B : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 1
  have hB : ButsonTowers.IsHadamard B := by
    refine ⟨by decide, by intro p q; exact Or.inl rfl, ?_⟩
    ext p q
    fin_cases p
    fin_cases q
    rw [Matrix.mul_apply]
    norm_num [Matrix.transpose_apply, B, order, Matrix.smul_apply, Matrix.one_apply] <;> rfl
  refine ⟨1, B, tensor B Y, hB, tensor_hadamard hB hY, ?_⟩
  rw [tensor_distance hB.2.1]
  norm_num [order]

theorem fractional_bddBelow {X : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X) :
    BddBelow (fractionalCosts X) := by
  refine ⟨0, ?_⟩
  rintro c ⟨Ω, inst, Y, w, h, rfl⟩
  exact_mod_cast (Finset.sum_nonneg fun z _ =>
    mul_nonneg (h.nonneg z) (distance_nonneg hX (h.sign z)) :
    0 ≤ expectedDistance X Y w)

theorem relaxation_bounds {X Y : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X)
    (hY : ButsonTowers.IsHadamard Y) :
    sInf (fractionalCosts X) ≤ sInf (stabilizedCosts X) ∧
      sInf (stabilizedCosts X) ≤ sInf (repairCosts X) := by
  have hb := fractional_bddBelow hX
  have hne : (repairCosts X).Nonempty := ⟨(distance X Y : ℚ), Y, hY, rfl⟩
  exact ⟨csInf_le_csInf hb (hne.mono (repair_subset_stabilized X)) (stabilized_subset_fractional X),
    csInf_le_csInf (hb.mono (stabilized_subset_fractional X)) hne (repair_subset_stabilized X)⟩

end TensorRepair
