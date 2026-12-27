/- Source: claude-review-four, Young/Review/FourPublished.lean. -/
import WithBV.FourKhale
import WithBV.FM.Model6
import WithBV.FD.Final

/-!
# H(16m) from two published theorems

`four_doublings_two_theorems`: H(16m) from Teravainen's Theorem 1.1
(arXiv:2610.03707v2, `Review.Lemma1.TeravainenThm11`, stated by
claude-young-review) and Khale's Theorem 1.1 (`ShortKhale.KhaleThm11`,
stated by claude-short-khale).

- `TeravainenThm11 -> TransferHyp` (`Young.FD.transferHyp_of_tera`, this tree),
  `TransferHyp -> FormsHyp` (`Young.FM.formsHyp_of_transfer`, claude-review-base).
- `KhaleThm11 -> ShortGen` (`ShortKhale.YR.shortGen_of_khale`, claude-short-khale),
  `ShortGen -> ShortFour` (`shortFour_of_gen`, this tree).

Everything else (ThreeLogSmooth, Lemmas 5.1 and 5.2, the arithmetic large sieve,
Siegel's theorem) is proved.
-/

namespace Young.Review

theorem four_doublings_two_theorems (hT : Review.Lemma1.TeravainenThm11)
    (hK : ShortKhale.KhaleThm11) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in Filter.atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_of_khale (Young.FM.formsHyp_of_transfer (Young.FD.transferHyp_of_tera hT)) hK

end Young.Review
