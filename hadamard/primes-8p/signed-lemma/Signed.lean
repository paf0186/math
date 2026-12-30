import Signed.Start
import Signed.Correct
import Signed.Assemble
import Signed.Match
import Signed.Finish
import Signed.Quaternary

/-! Signed refinement of Young 2612.10047, Theorem 2.1. -/
namespace Young.Eight.Rows.Signed

theorem signedWidth : SignedWidthGoal :=
  assemble start correct pairRows addRows matchRows

theorem cells :
    Exists fun C : Nat => forall {x k n e u Q r : Nat},
      2 <= k -> Packets x k -> Dimensions x k 10 n e u Q ->
      10 <= Real.log u -> ThreeSquares (u+1) ->
      C*(B k)^3*(D k*e)^14 <= r -> H (4*r) -> Cells (4*n*r) :=
  cells_of_signedWidth signedWidth fill

theorem quaternary :
    Exists fun C : Nat => forall {x k n e u Q r : Nat},
      2 <= k -> Packets x k -> Dimensions x k 10 n e u Q ->
      10 <= Real.log u -> ThreeSquares (u+1) ->
      C*(B k)^3*(D k*e)^14 <= r -> H (4*r) -> Quaternary (4*n*r) := by
  cases cells with
  | intro C h =>
    refine Exists.intro C ?_
    intro x k n e u Q r hk packets dims logU gap fit seed
    exact (h hk packets dims logU gap fit seed).quaternary

end Young.Eight.Rows.Signed
