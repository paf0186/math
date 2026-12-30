import Package.Orders
import Package.RateOrders
import PrimeOrders.GRH
import Main

namespace Young.SignedOrders
open Eight.Rows.Signed PrimeOrders Primes8p

theorem signedPredecessorOrdersClosed :
    AlmostOdd (fun m => Quaternary (4*m) /\ Tiled (4*m)) /\
    AlmostPrime (fun P => Exists fun j : Nat => Exists fun m : Nat =>
      1 <= j /\ Odd m /\ P = 2^j*m+1 /\ Quaternary (4*m) /\ Tiled (4*m) /\
      (2 <= j -> Quaternary (P-1) /\ Tiled (P-1) /\ H (8*P))) :=
  signedPredecessorOrders (dyadicG LFunction_ne_zero_of_half_lt_re)

theorem signedOrdersClosed :
    AlmostOdd (fun m => Quaternary (4*m) /\ Tiled (4*m)) /\
    AlmostPrime (fun P => Exists fun j : Nat => Exists fun m : Nat =>
      1 <= j /\ Odd m /\ P = 2^j*m+1 /\ Quaternary (4*m) /\ Tiled (4*m) /\
      (2 <= j -> Quaternary (P-1) /\ Tiled (P-1) /\ H (8*P)) /\ Table P j) :=
  signedOrders (dyadicG LFunction_ne_zero_of_half_lt_re)

theorem signedRateOrdersClosed :
    RateOdd (fun m => Quaternary (4*m) /\ Tiled (4*m)) /\
    RatePrime (fun P => Exists fun j : Nat => Exists fun m : Nat =>
      1 <= j /\ Odd m /\ P = 2^j*m+1 /\ Quaternary (4*m) /\ Tiled (4*m) /\
      (2 <= j -> Quaternary (P-1) /\ Tiled (P-1) /\ H (8*P)) /\ Table P j) :=
  signedRateOrders (dyadicG LFunction_ne_zero_of_half_lt_re)

end Young.SignedOrders
