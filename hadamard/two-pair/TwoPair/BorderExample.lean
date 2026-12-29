module

public import TwoPair.TableBorder

/-!
# Short checks for the two parities of the border
-/

@[expose] public section

namespace TwoPair.BorderExample

def even (i : Fin 4) (x : ZMod 10) : ℤ :=
  if x ∈ ![[0,1,4,5],[1,3,4,5,7],[1,2,3,5,6],[1,3,5,6,8]] i then -1 else 1

def odd (_ : Fin 4) (x : ZMod 3) : ℤ := if x=1 then -1 else 1

theorem test_even : DefectPaired 0 even := by
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals try unfold Signs
  all_goals decide +kernel

theorem test_odd : DefectPaired 0 odd := by
  refine ⟨⟨?_,?_⟩,?_⟩
  all_goals try unfold Signs
  all_goals decide +kernel

end TwoPair.BorderExample
