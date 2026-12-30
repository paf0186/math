import Young.Classes
import Young.DivisorSum
import Young.LargeDivisors
import Young.LargeWeight

open ButsonTowers.ShortIntervalLengths

namespace Young.Sieve

theorem largeDivisors : LargeDivisors :=
  largeSum largeDivisorCount largeWeight

theorem density {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (linear : LinearForms) (sw : SiegelWalfisz)
    (large : UniformBound LargePrimeBound) (small : SmallDivisors) : PositiveDensity :=
  density_of_sieves smooth linear sw large (smallPairSum small largeDivisors)

theorem density_of_weighted_sieves {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (linear : LinearForms) (sw : SiegelWalfisz)
    (large : UniformBound LargePrimeBound) (weighted : WeightedSieves) : PositiveDensity :=
  density smooth linear sw large (small_of_classes (classes_of_weighted weighted))

end Young.Sieve
