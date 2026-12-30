import WholeLines.Critical

/-! Sign combinations on the surviving columns of a sampled row span. -/

open Finset Matrix

namespace WholeLines

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coefficients of a signed original row among the lost rows. -/
def CoordinateSignLine (R : Finset I) (x : I → ℚ) : Prop :=
  ∃ a ∈ R, (x a = 1 ∨ x a = -1) ∧ ∀ i, i ≠ a → x i = 0

/-- Signed halves on a closed four-set, with parity opposite to the
common column product. -/
def ClosedHalfSignLine (H : Matrix I I ℚ) (Q : Finset I) (x : I → ℚ) : Prop :=
  Q ∈ closedSets H ∧
    (∀ i ∉ Q, x i = 0) ∧
    (∀ i ∈ Q, x i = 1 / 2 ∨ x i = -1 / 2) ∧
    (∏ i ∈ Q, (2 * x i)) = -quartic H Q

/-- Classification of all sign combinations of the lost rows on the
surviving columns. -/
def SignLineClassification (H : Matrix I I ℚ) (R C : Finset I) : Prop :=
  ∀ x : I → ℚ, (∀ i ∉ R, x i = 0) →
    (∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1) ↔
      CoordinateSignLine R x ∨ ∃ Q ⊆ R, ClosedHalfSignLine H Q x

/-- Distinct closed four-sets contained in the lost rows are disjoint. -/
def LostClosedDisjoint (H : Matrix I I ℚ) (R : Finset I) : Prop :=
  ∀ Q ∈ closedSets H, Q ⊆ R → ∀ T ∈ closedSets H, T ⊆ R → Q ≠ T → Disjoint Q T

end WholeLines
