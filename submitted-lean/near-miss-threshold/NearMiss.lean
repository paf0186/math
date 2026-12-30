module

public import NearMiss.Bounds
public import NearMiss.Invariance
public import NearMiss.Obstruction
public import NearMiss.Cutoff
public import NearMiss.Threshold
public import NearMiss.Mark

/-! Apply both bounds to a nearest Hadamard matrix. -/

public section
namespace NearMiss

variable {n : Nat} {X : Mat n}

theorem minDist_bounds (hX : IsSign X) (hex : Exists (fun Y : Mat n => IsHadamard Y)) :
    And (absSum X <= 4 * ((n : Int) - 1) * minDist X)
        (gramError X <= 8 * ((n : Int) - 1) * minDist X ^ 2) := by
  cases (minDist_spec X hex).1 with
  | intro Y hY =>
    rw [<- hY.2]
    exact And.intro (absSum_le hX hY.1) (gramError_le hX hY.1)

end NearMiss
