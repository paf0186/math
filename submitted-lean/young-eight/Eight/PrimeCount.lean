import Eight.PrimeOdd
import Eight.Reciprocal
import PrimeOrders.Closed

/- Use the short interval estimate from the primes project
in place of Young 2612.10047, Lemma 9.2 and Section 10. -/
namespace Young.Eight

theorem primeTests_of_replacement (rep : PrimeOrders.UniformReplacement)
    (start C : Nat) : PrimeTests start C :=
  primeTests_of_odd (Primes.odd_count primeSupply rep PrimeOrders.package_si start C)

end Young.Eight
