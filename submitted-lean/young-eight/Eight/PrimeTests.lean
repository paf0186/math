import Eight.Reduction
import Eight.PrimeCount
import Eight.Young91

namespace Young.Eight

/-- Exceptional count for the arithmetic test of Young 2612.10047,
Sections 8 to 11, with arbitrary fixed construction constants. -/
theorem primeTests : forall start C : Nat, PrimeTests start C :=
  primeTests_of_replacement PrimeOrders.uniformReplacement

end Young.Eight
