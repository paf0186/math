/- Source: young/mesh-2313, MeshPairBound.lean. -/
import WithBV.Sharp.MeshBound
import WithBV.Sharp.MeshResidues

/-! Use the improved residue cost in the fixed-width proof. -/

open Young Young.Explicit ReviewMoments Young.Explicit3
open ReviewCutoff (D BMORTheorem12 specializeBMOR)

namespace MeshPairBound

theorem cutoff_of_published_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : tower 2864 ≤ x) : x / 3264000000 < D x :=
  MeshBound.cutoffWith_weak (k := 2770) (by decide) (by decide)
    (MeshResidues.packets (specializeBMOR bmor)) (specializeBMOR bmor) helfgott x hx

theorem uniform_of_published_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^2771 ≤ D x :=
  MeshBound.uniformWith (m := 2864) (by rw [Balanced.topIndex_eq]; decide) (by decide)
    (MeshResidues.packets (specializeBMOR bmor)) (cutoff_of_published_weak bmor helfgott) x hx

theorem cutoff_of_published (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : tower 2864 ≤ x) : x / 3264000000 < D x :=
  cutoff_of_published_weak bmor (helfgottWeak_of_main helfgott) x hx

theorem uniform_of_published (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^2771 ≤ D x :=
  uniform_of_published_weak bmor (helfgottWeak_of_main helfgott) x hx

end MeshPairBound
