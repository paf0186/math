import Package.Orders
import Package.Young
import Package.RateOrders

/- Endpoints and the meanings of the matrix orders, samples, and
   analytic inputs. The subsidiary audits list the imported results. -/
open Young Young.SignedOrders

#print PrimeOrders.G
#print PrimeOrders.Dyadic
#print Eight.Rows.Signed.Quaternary
#print Eight.Rows.Signed.Cells
#print Primes8p.Tiled
#print Young.H
#print Young.SignedOrders.Row
#print Table
#print AlmostOdd
#print AlmostPrime
#print PrimeOrders.Primes.countAll
#print PrimeOrders.Primes.oddPrimes
#print Young.Results.primes

#check signedPredecessorOrders
#print axioms signedPredecessorOrders
#check signedOrders
#print axioms signedOrders
#check determinantTransfer
#print axioms determinantTransfer
#check scaleTransfer
#print axioms scaleTransfer
#check predecessorRow
#print axioms predecessorRow
#check row16
#print axioms row16

#print Eight.Packets
#print Eight.B
#print Eight.g
#print Eight.G
#print Eight.D
#print Eight.M
#print YoungPacketSchedule
#print cofactorStage
#print PrimeOrders.Primes.standard
#print PrimeOrders.Primes.stage
#print PrimeOrders.Primes.InScale
#print PrimeOrders.Primes.Grid
#print PrimeOrders.Primes.cutoff
#print PrimeOrders.Primes.onGridFills
#print PrimeOrders.Primes.fills
#print Young.recip
#print YoungHit
#print YoungMass
#print YoungDivisorEstimate
#print YoungExcluded
#print YoungAdmissible
#check young_almost_odd_tiled
#print axioms young_almost_odd_tiled
#check young_admissible_density
#print axioms young_admissible_density

#print Safe
#print Hit
#print AtOddPart
#print ClassHit
#print rateFills
#print RateMass
#print factorRate
#print RateOdd
#print RatePrime
#check signedRateOrders
#print axioms signedRateOrders
