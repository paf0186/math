import WholeLines.Exceptional
import WholeLines.Law

/-! Geometric conditions on a sample of missing lines. -/

open Finset Matrix
noncomputable section
namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]

def Separated (H : Matrix I I ℚ) (R : Finset I) : Prop :=
  ∀ Q ∈ sampledExceptional H R, ∀ T ∈ sampledExceptional H R,
    Q ≠ T → Disjoint Q T

def Witnesses (H : Matrix I I ℚ) (R C : Finset I) : Prop :=
  ∀ Q ∈ sampledExceptional H R, Q ∉ closedSets H →
    ∃ j ∉ C, (∏ i ∈ Q, H i j) * quartic H Q < 0

def SmallPairs (H : Matrix I I ℚ) (R : Finset I) : Finset (PairIndex I) :=
  (sampledPairs R).filter fun A => ∀ B ∈ sampledPairs R, |centeredGram H A B| ≤ 1/2

def pairCoeff (x : I → ℚ) (A : PairIndex I) : ℚ :=
  x A.val.1 * x A.val.2

def pairEnergy (R : Finset I) (x : I → ℚ) : ℚ :=
  ∑ A ∈ sampledPairs R, (pairCoeff x A)^2

def SmallResiduals (H : Matrix I I ℚ) (R : Finset I) (x : I → ℚ) (η : ℚ) : Prop :=
  ((∑ i, x i^2) - 1)^2 ≤ η * pairEnergy R x ∧
  (∑ A ∈ SmallPairs H R, (pairCoeff x A)^2) ≤ η * pairEnergy R x ∧
  ∀ A ∈ sampledPairs R, ∀ B ∈ sampledPairs R, 1/2 < |centeredGram H A B| →
    (pairCoeff x A + centeredGram H A B * pairCoeff x B)^2 ≤ η * pairEnergy R x

end WholeLines
