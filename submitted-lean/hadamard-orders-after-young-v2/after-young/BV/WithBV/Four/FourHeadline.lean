/- Source: claude-review-four, Young/Review/FourHeadline.lean. -/
import WithBV.Four.FourRep
import WithBV.FM.Main
import Young.Three.Top
import WithBV.Four.Four52
import WithBV.Four.Arithmetic

/-! The fourth moment follows from FormsHyp. The library supplies
Young's two sieve estimates and the arithmetic large sieve. -/

open Filter
namespace Young.Review

theorem four_doublings_headline (hF : Young.FM.FormsHyp) (sh : ShortFour)
    (ls : LS.ArithLargeSieve) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_rep4 Young.Six.threeLogSmooth (Young.FM.fourthMoment_of_forms hF) sh ls h52

/-- With Young's Lemma 5.2 proved (claude-review-base): H(16m) from
Montgomery's arithmetic large sieve and the draft's Lemma "forms" (for the
eighteen forms) and (short). -/
theorem four_doublings_final_three (hF : Young.FM.FormsHyp) (sh : ShortFour)
    (ls : LS.ArithLargeSieve) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_headline hF sh ls youngLemma52

/-- H(16m) from the draft's Lemma "forms" (for the eighteen forms) and (short)
alone. The arithmetic large sieve enters with constant 36 through
codex-young-lean2's `LS.arithLargeSieve36` (from the multiplicative large
sieve) and `fourLarge_with`. -/
theorem four_doublings_final_two (hF : Young.FM.FormsHyp) (sh : ShortFour) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_52 Young.Six.threeLogSmooth
    (replace_of youngLemma51Two (holderGcd youngLemma52) (Young.FM.fourthMoment_of_forms hF))
    (classMass_of_short sh) (fourLarge_with (by norm_num) LS.arithLargeSieve36) youngLemma52

end Young.Review
