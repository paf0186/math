import Eight.Finite
import Eight.Original
import Eight.PrimeTests

/- Young 2612.10047, Theorem 1.1. -/
open Filter
namespace Young

theorem Eight.sectionEight : Eight.SectionEight := by
  cases Eight.buildMatrices with | intro start h =>
  cases h with | intro C build =>
  exact Eight.sectionEight_of_matrices build

theorem almostAllEightRate : AlmostAllEightRate :=
  Eight.rate_of_rows Eight.finishRows Eight.primeTests

theorem almostAllEight : AlmostAllEight :=
  almostAllEightRate.almostAll

theorem densityEight (eps : Real) (he : 0 < eps) :
    Filter.Eventually (fun x : Nat => (1/8 - eps)*x <= (orders x).card) atTop :=
  almostAllEight.density eps he

theorem almostAll64_from_eight (eps : Real) (he : 0 < eps) :
    Filter.Eventually (fun X : Nat => ((missing64 X).card : Real) <= eps * X) atTop :=
  almostAllEight.to64 eps he

end Young
