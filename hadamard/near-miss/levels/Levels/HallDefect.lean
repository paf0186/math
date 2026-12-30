module

public import NearMiss.Threshold

@[expose] public section

namespace Levels

open NearMiss NearMiss.Cutoff

/-- The normalized positive complete bipartite defect on both axes.
The four rows in `R` and the four columns in `C` name the small parts. -/
structure PositiveHallDefect {n : Nat} (X : Mat n) (R C : Finset (Fin n)) : Prop where
  sign : IsSign X
  order_ge : 12 <= n
  order_mod : n % 8 = 4
  row_card : R.card = 4
  col_card : C.card = 4
  row_defect : forall i j, defect X i j = if (i ∈ R ↔ j ∈ R) then 0 else 2
  col_defect : forall i j, defect X.transpose i j = if (i ∈ C ↔ j ∈ C) then 0 else 2

end Levels
