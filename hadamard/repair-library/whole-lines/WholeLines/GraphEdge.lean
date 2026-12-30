import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs

open Finset Matrix

namespace WholeLines

variable {I : Type*} [DecidableEq I]

/-- Two closed four-sets are adjacent when the rows of their corner are orthogonal. -/
def GraphEdge (H : Matrix I I ℚ) (Q P : Finset I) : Prop :=
  ∀ i ∈ Q, ∀ k ∈ Q, i ≠ k → ∑ j ∈ P, H i j * H k j = 0

end WholeLines
