import Signed.Quaternary
import Primes8p.Basic

/- Tiled k has real order 2*k. In the middle and last rows we
   also retain the quaternary predecessor and its tiling. -/
namespace Young.SignedOrders
open Eight.Rows.Signed Primes8p

def Row (q : Nat) : Prop := Quaternary q /\ Tiled q /\ H (2*q)

def Table (P j : Nat) : Prop :=
  H (32*P) /\
  (j = 1 -> Row (16*P)) /\
  (2 <= j -> Quaternary (P-1) /\ Tiled (P-1) /\ H (8*P)) /\
  (j = 2 -> Row (4*P)) /\
  (3 <= j -> Row (2*P))

end Young.SignedOrders
