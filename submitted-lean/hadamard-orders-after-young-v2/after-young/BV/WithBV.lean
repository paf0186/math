import WithBV.AfterYoung
import WithBV.Sharp.ReviewCutoff
import WithBV.Published
import WithBV.Four.FourPublished
import WithBV.FourKhale
import WithBV.KhaleResults
import WithBV.ShortKhale.GenFinal
import WithBV.Four.RepCount
import WithBV.Review.Almost.MainTerm
import WithBV.FourReview
import WithBV.AlmostResults
import WithBV.ModelInputs
import WithBV.Headlines
import WithBV.Density
import Young.A11
import WithBV.Dyadic

open ButsonTowers.ShortIntervalLengths
namespace Young.Analytic

theorem relativeCounts : RelativeCounts := dyadicRelative 3

theorem density {κ n₀ : ℕ} (hκ : 1 ≤ κ) (five : AppendixA.FiveLogSmooth κ n₀)
    (linear : LinearForms) (weighted : Sieve.WeightedSieves) : PositiveDensity :=
  A11.density_of_relative hκ five linear relativeCounts weighted

theorem density_three {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (linear : LinearForms) (weighted : Sieve.WeightedSieves) : PositiveDensity :=
  Sieve.density_of_relative smooth linear relativeCounts weighted

end Young.Analytic
