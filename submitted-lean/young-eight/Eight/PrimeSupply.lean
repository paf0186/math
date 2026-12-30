import Eight.Arithmetic
import Young.Variance

open Filter Finset
namespace Young.Eight

/-- The primes used to count divisors in Young 2612.10047, Section 11.
The lower endpoint allows a common polynomial in log X for the cost
of the test from Section 8. -/
def PrimeSupply : Prop :=
  forall eta : Real, 0 < eta -> Filter.Eventually (fun X : Nat =>
    Exists fun k : Nat => Exists fun P : Finset Nat =>
      2 <= k /\ Packets (4*X) k /\ (M k : Real) <= Real.log X / 2 /\
      64 <= recip P * Real.log (Real.log X) ^ (-1 + eta) /\
      forall r : Nat, Membership.mem P r ->
        r.Prime /\ Dvd.dvd (M k) (r-1) /\ Real.log X ^ 4000 <= r /\ r^2 <= X) atTop

end Young.Eight
