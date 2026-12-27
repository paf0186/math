/- Source: claude-review-four, Young/Review/FourFinal.lean. -/
import WithBV.Four.FourFirst
import WithBV.Four.Recip
import WithBV.Four.ModelAssembly
import WithBV.Four.ClassMass
import WithBV.Four.SecondReduce
import WithBV.Four.HolderI1
import WithBV.Four.FourLargeLS

/-!
# `RecipAP` discharged

`RecipAP` is proved from Siegel-Walfisz (`Young.Review.Recip.recip_lower`),
so the H(16m) theorem depends only on the draft's analytic estimates
(replace), (model), the second moment, and the library's `ThreeLogSmooth`.
-/

open Filter
namespace Young.Review

theorem recipAP : RecipAP := by
  obtain ⟨Y0, h⟩ := Recip.recip_lower
  filter_upwards [eventually_ge_atTop Y0] with y hy z yz j j1 hj
  exact h y hy z yz j j1 hj

theorem four_doublings_final {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (rep : Replace) (mod : Model) (m2 : SecondMoment) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_split smooth rep mod m2 recipAP

/-- H(16m) with (model) replaced by the residue-class masses of Section 5:
the lower sieve, local densities and band estimates are proved. -/
theorem four_doublings_mass {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (rep : Replace) (mass : ModelMass) (m2 : SecondMoment) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_final smooth rep (model_of_mass mass) m2

/-- H(16m) with (model) replaced by (eq:class) of four-density.tex. -/
theorem four_doublings_class {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (rep : Replace) (cm : ClassMass) (m2 : SecondMoment) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_mass smooth rep (modelMass_of_class cm) m2

/-- H(16m) with the second moment replaced by (eq:four-large) and the
Holder integral of four-second.tex. -/
theorem four_doublings_parts {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (rep : Replace) (cm : ClassMass) (fl : FourLarge) (hs : HolderSum) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_class smooth rep cm (secondMoment_of_parts fl hs)

/-- The Holder integral of four-second.tex is proved from Young's Lemma 5.2. -/
theorem four_doublings_52 {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (rep : Replace) (cm : ClassMass) (fl : FourLarge) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_parts smooth rep cm fl (holderSum_of (holderI1 h52) (holderI2 h52))

/-- H(16m) for a positive proportion of odd m. The second moment of
four-second.tex is now derived from two published theorems: Montgomery's
arithmetic large sieve and Young's Lemma 5.2. -/
theorem four_doublings_published {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (rep : Replace) (cm : ClassMass) (ls : LS.ArithLargeSieve) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop, δ*x ≤ (Young.Results.oddOrders16 x).card :=
  four_doublings_52 smooth rep cm (fourLarge ls) h52

end Young.Review
