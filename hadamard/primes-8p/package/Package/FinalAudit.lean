import Package.Orders
import Package.Young
import Package.Rates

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

#print YoungPacketSchedule
#print YoungHit
#print YoungMass
#print YoungDivisorEstimate
#print YoungExcluded
#print YoungAdmissible
#check young_almost_odd_tiled
#print axioms young_almost_odd_tiled
#check young_admissible_density
#print axioms young_admissible_density

#print factorRate
#print RateOdd
#print RatePrime
