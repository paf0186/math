import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs

open Finset Matrix

namespace WholeLines

variable {I : Type*} [DecidableEq I]

/-- Two closed four-sets are adjacent when the rows of their corner are orthogonal. -/
def GraphEdge (H : Matrix I I Rat) (Q P : Finset I) : Prop :=
  forall i, Membership.mem Q i -> forall k, Membership.mem Q k -> Not (i = k) ->
    P.sum (fun j => H i j * H k j) = 0

end WholeLines
