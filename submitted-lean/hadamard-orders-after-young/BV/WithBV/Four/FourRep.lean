/- Source: claude-review-four, Young/Review/FourRep.lean. -/
import WithBV.Four.FourFinal
import WithBV.Four.RepMain
import WithBV.Four.GcdFinal
import WithBV.Four.CMFinal

/-!
# H(16m) with (replace) reduced to Young's Lemma 5.1 and (holder)
-/

open Filter
namespace Young.Review

theorem four_doublings_rep {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (h51 : YoungLemma51Two) (hA : HolderGcd) (h4 : FourthMoment)
    (cm : ClassMass) (ls : LS.ArithLargeSieve) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_published smooth (replace_of h51 hA h4) cm ls h52

/-- H(16m) from published theorems and two draft estimates: the fourth
moment of (holder) and (eq:class). -/
theorem four_doublings_rep2 {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (h51 : YoungLemma51Two) (h4 : FourthMoment)
    (cm : ClassMass) (ls : LS.ArithLargeSieve) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_rep smooth h51 (holderGcd h52) h4 cm ls h52

/-- H(16m) from published theorems (Young Lemmas 5.1 and 5.2, Montgomery's
arithmetic large sieve, the library's ThreeLogSmooth) and two draft
estimates: the fourth moment of (holder) and (short). Siegel-Walfisz and
the prime number theorem enter as proved theorems (claude-lean-analytic). -/
theorem four_doublings_rep3 {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (h51 : YoungLemma51Two) (h4 : FourthMoment) (sh : ShortFour)
    (ls : LS.ArithLargeSieve) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_rep2 smooth h51 h4 (classMass_of_short sh) ls h52

/-- H(16m) with Young's Lemma 5.1 proved (claude-review-base's elementary
sieve): from ThreeLogSmooth, Young's Lemma 5.2, Montgomery's arithmetic large
sieve, and the two draft estimates `FourthMoment` and `ShortFour`. -/
theorem four_doublings_rep4 {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (h4 : FourthMoment) (sh : ShortFour)
    (ls : LS.ArithLargeSieve) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_rep3 smooth youngLemma51Two h4 sh ls h52

end Young.Review
