module

public import Levels.Completion.Bound
public import Levels.Completion.Witness

/-! The whole assertion, with no remaining certificate hypothesis. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Counterexample

theorem failure : And (IsSign X) (And (Perfect X) (And (Perfect X.transpose)
      (And (Not (Extends X)) (And (Extra X 8) (forall k, Extra X k -> k <= 8))))) :=
  sharp shortOdd_all

end NearMiss.Levels.Completion.Counterexample
