/- Source: claude-six-products, Top.lean. -/
import Young.Six.AssemblyFinal
import Young.Six.Bridge
import Young.Six.Atoms
import Young.Six.Minor
import Young.Six.MainTerm
import Young.Six.SmallDenFinal
import Young.Six.DecayFinal
import Young.Uniform

/-!
# `SixProducts` with no hypotheses

smaller-full.tex Sections 1 and 2: Section 1 (`exists_setup`, `Setup.basic`,
prime count from the central binomial), the atom and joint bounds (1),
the arc decay (3), the small denominators (4), the bound away from the arcs,
Parseval, the model decay, the singular integral, and the assembly of (2).
-/

open scoped Classical

namespace Young.Six

/-- smaller-full.tex Section 2: every `n` in the ranges of `SixProducts` is a sum of
six products of the stated shape. -/
theorem six_products : Explicit.SixProducts :=
  six_of_circlePos fun σ h6 => by
    have hb := σ.basic
    have ha := σ.atomBound hb
    exact σ.circlePos_of h6 hb (σ.arcDecay hb) (σ.offArc hb ha) (σ.energy hb ha)
      (σ.smallDenominators hb) (σ.iDecay hb) (σ.mainTerm hb h6)

/-- `Explicit.smallerCutoff` with `SixProducts` discharged: only `MomentEstimates` remains. -/
theorem smallerCutoff_of_moments (x : ℝ) (hx : Explicit.tower 800000 ≤ x)
    (est : ∀ y : ℝ, x / 2000 ≤ y → y ≤ x → Explicit.MomentEstimates y) :
    x / 3264000000 < (Young.orders ⌊x⌋₊).card :=
  Explicit.smallerCutoff six_products x hx est

/-- `Explicit.uniform` with `SixProducts` discharged: only `MomentEstimates` remains. -/
theorem uniform_of_moments
    (est : ∀ x : ℝ, Explicit.tower 800000 ≤ x →
      ∀ y : ℝ, x / 2000 ≤ y → y ≤ x → Explicit.MomentEstimates y)
    (x : ℝ) (hx : 1 ≤ x) : x / 2 ^ 777679 ≤ (Young.orders ⌊x⌋₊).card :=
  Explicit.uniform six_products est x hx

end Young.Six
