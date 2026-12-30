import Levels.Boundary
import Levels.Study
import Young.Widths

namespace NearMiss.Levels
variable {n : Nat} {X : Mat n}

theorem order_of_repairable (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (hr : repairable X) :
    And (Young.H n) (absSum X <= 4 * ((n:Int)-1) * minDist X) := by
  cases (repairable_iff hx hn h4).mp hr with | intro K hk =>
    exact And.intro (real_of_int (by omega) hk.1)
      (minDist_bounds hx (Exists.intro K hk.1)).1

end NearMiss.Levels
