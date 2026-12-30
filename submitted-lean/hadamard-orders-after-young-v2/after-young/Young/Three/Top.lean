/- Sources: the cubic assembly by claude-six-products and the main term
   and smooth-number bridge by claude-review-base. -/
import Young.Three.Assembly
import Young.ThreeSmooth
import Young.Six.DecayFinal
import Young.Three

open ButsonTowers.ShortIntervalLengths

namespace Young.Six

/-- three.tex (2) for every three-product setup. -/
theorem circlePos_three (σ : Setup) (h3 : σ.h = 3) : σ.CirclePos := by
  have hb := σ.basic
  exact σ.circlePos3 h3 hb (σ.arcDecay hb) (σ.offArc hb (σ.atomBound hb)) (σ.iDecay hb)

theorem three_products : Explicit.Products 3 :=
  products3_of_circlePos circlePos_three

theorem threeSmallProducts : AppendixA.ThreeSmallProducts :=
  threeSmallProducts_of_circlePos circlePos_three

theorem threeLogSmooth150 : ThreeLogSmooth 150 (2^3900) :=
  threeLogSmooth150_of_circlePos circlePos_three

theorem threeLogSmooth : ThreeLogSmooth 200 (2^3900) :=
  threeLogSmooth_of_circlePos circlePos_three

end Young.Six

namespace Young.Explicit.Three

theorem cutoff_of_moments (x : ℝ) (hx : tower 31000 ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card :=
  cutoff Six.three_products x hx est

theorem uniform_of_moments
    (est : ∀ x : ℝ, tower 31000 ≤ x →
      ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^29867 ≤ (orders ⌊x⌋₊).card :=
  uniform Six.three_products est x hx

end Young.Explicit.Three

/-- The statement in claude-review-base's ThreeLogSmoothFinal.lean. -/
theorem Young.threeLogSmooth : ThreeLogSmooth 200 (2^3900) :=
  Young.Six.threeLogSmooth
