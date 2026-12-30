/- Source: claude-review-cutoff, ReviewCutoff.lean.
   Only the estimates used in the sharp density proof are included. -/
import WithBV.Sharp.BridgeArithLS
import WithBV.Sharp.PublishedBMOR
import WithBV.Explicit3.HelfgottDerive
import Young.Three.Top

namespace ReviewCutoff

open Young Young.Explicit ReviewMoments Young.Explicit3

/-- Count real Hadamard orders up to a real endpoint, including order one. -/
noncomputable def D (x : ℝ) : ℝ := (Young.orders ⌊x⌋₊).card

theorem pairCount_weak (bmor : BMOR12) (helfgott : HelfgottWeak) : PairCountHyp :=
  pairCountPos bmor helfgott

theorem moments_weak (bmor : BMOR12) (helfgott : HelfgottWeak) {m : ℕ} (hm : 4503 ≤ m)
    (x : ℝ) (hx : tower m ≤ x) (y : ℝ) (lo : x / 2000 ≤ y) (_hi : y ≤ x) :
    MomentEstimates y :=
  momentEstimates_from bmor (pairCount_weak bmor helfgott) momentHyp hm y
    ((div_le_div_of_nonneg_right hx (by norm_num : (0 : ℝ) ≤ 2000)).trans lo)

theorem three_cutoff_weak (bmor : BMOR12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : tower 31000 ≤ x) : x / 3264000000 < D x :=
  Three.cutoff Young.Six.three_products x hx (moments_weak bmor helfgott (by decide) x hx)

theorem pairCount (bmor : BMOR12) (helfgott : HelfgottMain) : PairCountHyp :=
  pairCount_weak bmor (helfgottWeak_of_main helfgott)

theorem moments (bmor : BMOR12) (helfgott : HelfgottMain) {m : ℕ} (hm : 4503 ≤ m)
    (x : ℝ) (hx : tower m ≤ x) (y : ℝ) (lo : x / 2000 ≤ y) (_hi : y ≤ x) :
    MomentEstimates y :=
  moments_weak bmor (helfgottWeak_of_main helfgott) hm x hx y lo _hi

theorem three_cutoff (bmor : BMOR12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : tower 31000 ≤ x) : x / 3264000000 < D x :=
  three_cutoff_weak bmor (helfgottWeak_of_main helfgott) x hx

end ReviewCutoff
