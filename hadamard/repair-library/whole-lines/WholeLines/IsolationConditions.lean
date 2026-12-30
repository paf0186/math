import WholeLines.Conditions
import WholeLines.Isolation

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}

theorem isolated_pairs_eq_small_pairs (h : ButsonTowers.IsHadamard H) (R : Finset I) :
    isolatedPairs H R = SmallPairs H R := by
  ext A
  exact (mem_isolated_pairs_iff_small h R A).trans (by rw [SmallPairs, Finset.mem_filter])

end WholeLines
