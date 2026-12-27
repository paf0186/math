/- Source: claude-short-khale, WithBV/ShortKhale/Final.lean. -/
import WithBV.ShortKhale.Pointwise
import WithBV.ShortKhale.MeanShort

/-!
# `Review.Almost.Short` from Khale's Theorem 1.1

Equation (short) of almost.tex, exactly as stated in `Review.Almost.Short`
(all moduli `1 <= d <= (log X)^2`), from `KhaleThm11` alone.
-/

namespace ShortKhale

theorem short_of_khaleThm11 (hK : KhaleThm11) : Review.Almost.Short :=
  shortOfVK (vkBound_of_khale hK)

/-- Only region (1.2) of Khale's theorem is used. -/
theorem short_of_khaleRegion12 (hK : KhaleRegion12) : Review.Almost.Short :=
  shortOfVK (fun b hb => vkOfStrip_holds (zeroFreeStrip' hK) b hb)

end ShortKhale
