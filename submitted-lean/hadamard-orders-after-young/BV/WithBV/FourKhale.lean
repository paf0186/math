/- Sources: claude-review-four, Review/FourPublished.lean and Review/ShortGen.lean,
   and claude-short-khale, ShortKhale/GenFinal.lean. -/
import WithBV.Four.FourHeadline
import WithBV.Four.ShortGen
import WithBV.ShortKhale.GenFinal

namespace Young.Review

theorem shortGen_of_yr (h : ShortKhale.YR.ShortGen) : ShortGen := h

theorem shortFour_of_khale (hK : ShortKhale.KhaleThm11) : ShortFour :=
  shortFour_of_gen (shortGen_of_yr (ShortKhale.YR.shortGen_of_khale hK))

theorem four_doublings_of_khale (hF : Young.FM.FormsHyp) (hK : ShortKhale.KhaleThm11) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in Filter.atTop, δ*x ≤ (Results.oddOrders16 x).card :=
  four_doublings_final_two hF (shortFour_of_khale hK)

end Young.Review
