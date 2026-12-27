/- Source: claude-review-four, Young/Review/FourFinal.lean.
   Expose the tuple count before applying the smooth width bound. -/
import WithBV.Four.FourRep
import WithBV.Four.Four52
import WithBV.Four.Arithmetic
import Young.Three.Top

namespace Young.Review

theorem fourTuples_52 (rep : Replace) (cm : ClassMass)
    (fl : FourLarge) (h52 : YoungLemma52) : Tuples.FourTuples :=
  fourTuples (firstMoment rep (model_of_mass (modelMass_of_class cm)))
    (secondMoment_of_parts fl (holderSum_of (holderI1 h52) (holderI2 h52))) recipAP

end Young.Review

namespace Young.Review

theorem fourTuples_published (rep : Replace) (cm : ClassMass)
    (ls : LS.ArithLargeSieve) (h52 : YoungLemma52) : Tuples.FourTuples :=
  fourTuples_52 rep cm (fourLarge ls) h52

theorem four_doublings_of_published (rep : Replace) (cm : ClassMass)
    (ls : LS.ArithLargeSieve) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in Filter.atTop, δ*x ≤ (Results.oddOrders16 x).card :=
  four_doublings_published Six.threeLogSmooth150 rep cm ls h52

end Young.Review

namespace Young.Review

theorem fourLarge_unconditional : FourLarge :=
  fourLarge_with (by norm_num : (0 : ℝ) < 36) LS.arithLargeSieve36

theorem fourTuples_of_class (rep : Replace) (cm : ClassMass)
    (h52 : YoungLemma52) : Tuples.FourTuples :=
  fourTuples_52 rep cm fourLarge_unconditional h52

theorem four_doublings_of_class (rep : Replace) (cm : ClassMass) (h52 : YoungLemma52) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in Filter.atTop, δ*x ≤ (Results.oddOrders16 x).card :=
  Headlines.four_doublings Six.threeLogSmooth150 (fourTuples_of_class rep cm h52)

end Young.Review

namespace Young.Review

theorem secondMoment : SecondMoment :=
  secondMoment_of_parts fourLarge_unconditional
    (holderSum_of (holderI1 youngLemma52) (holderI2 youngLemma52))

theorem fourTuples_of_estimates (rep : Replace) (cm : ClassMass) : Tuples.FourTuples :=
  fourTuples (firstMoment rep (model_of_mass (modelMass_of_class cm))) secondMoment recipAP

theorem four_doublings_of_estimates (rep : Replace) (cm : ClassMass) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in Filter.atTop, δ*x ≤ (Results.oddOrders16 x).card :=
  Headlines.four_doublings Six.threeLogSmooth150 (fourTuples_of_estimates rep cm)

theorem replace_of_moments (hg : HolderGcd) (h4 : FourthMoment) : Replace :=
  replace_of youngLemma51Two hg h4

theorem fourTuples_of_moments (hg : HolderGcd) (h4 : FourthMoment) (cm : ClassMass) :
    Tuples.FourTuples :=
  fourTuples_of_estimates (replace_of_moments hg h4) cm

theorem four_doublings_of_moments (hg : HolderGcd) (h4 : FourthMoment) (cm : ClassMass) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in Filter.atTop, δ*x ≤ (Results.oddOrders16 x).card :=
  four_doublings_of_estimates (replace_of_moments hg h4) cm

theorem holderGcd_unconditional : HolderGcd :=
  holderGcd youngLemma52

theorem replace_of_fourthMoment (h4 : FourthMoment) : Replace :=
  replace_of_moments holderGcd_unconditional h4

theorem fourTuples_of_fourthMoment (h4 : FourthMoment) (cm : ClassMass) :
    Tuples.FourTuples :=
  fourTuples_of_estimates (replace_of_fourthMoment h4) cm

theorem four_doublings_of_fourthMoment (h4 : FourthMoment) (cm : ClassMass) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in Filter.atTop, δ*x ≤ (Results.oddOrders16 x).card :=
  four_doublings_of_estimates (replace_of_fourthMoment h4) cm

end Young.Review
