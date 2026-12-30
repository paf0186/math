import TeraPrimes.Descent
import TeraPrimes.Major

namespace TeraPrimes

/-- Teravainen, arXiv:2610.03707v2, Proposition 7.2 at the maximal
cutoff, with the Cramer model. See primes-inputs.md for the inputs. -/
theorem maximalCutoff (S : NilData) (h : Inputs S) : Teravainen.MaximalCutoff :=
  from_major S h major

end TeraPrimes
