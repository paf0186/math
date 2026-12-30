import ListRepair.Scores
import Mathlib.Topology.Algebra.Order.Archimedean

/-! The Euclidean operator bound for an arbitrary real vector. -/
open Matrix
namespace ListRepair

theorem real_energy {I : Type*} [Fintype I] [DecidableEq I] {X H : Matrix I I ℚ}
    (hx : ButsonTowers.IsSignMatrix X) (hh : ButsonTowers.IsHadamard H)
    {C : ℝ} (ht : (size (fun i j => X i j ≠ H i j):ℝ) ≤ C * Fintype.card I)
    (v : I → ℝ) :
    (∑ i, (∑ k, (X i k:ℝ) * v k)^2) ≤
      (2 + 8*C) * Fintype.card I * ∑ k, (v k)^2 := by
  have hd : DenseRange (Pi.map (fun _ : I => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro w
  have h := (Rat.cast_le (K := ℝ)).mpr (scoreEnergy hh (split_difference hx hh.2.1) w)
  rw [energyDifference hx] at h
  simp only [mulVec,dotProduct,order] at h
  push_cast at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith

end ListRepair
