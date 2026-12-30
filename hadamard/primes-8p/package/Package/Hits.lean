import PrimeOrders.Primes.Tests

/- The gap is 1 - n modulo 64. Filtering the cofactor leaves
   at least six of the eight divisor classes above 1 modulo 8. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.SignedOrders
open PrimeOrders PrimeOrders.Primes

def Safe (n : Nat) : Prop :=
  n % 4 = 3 \/ (n % 8 = 5 /\ Ne (n % 32) 5) \/
  n % 16 = 9 \/ n % 64 = 33 \/ n % 64 = 49

def Hit (b m : Nat) : Prop :=
  Exists fun X : Nat => Dyadic X /\ b <= X /\ X <= m /\ m < 2*X /\
    PrimeOrders.Primes.hits Mode.extended X m ((eligibleFills b Mode.extended X).filter fun r => Safe (m/r))

def AtOddPart (F : Nat -> Prop) (P : Nat) : Prop :=
  Exists fun j : Nat => Exists fun m : Nat =>
    1 <= j /\ Odd m /\ P = 2^j*m+1 /\ F m

def AlmostOdd (F : Nat -> Prop) : Prop :=
  forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
    (((Icc 1 x).filter fun m => Odd m /\ Not (F m)).card : Real) <= eps*x) atTop

def AlmostPrime (F : Nat -> Prop) : Prop :=
  forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Real =>
    countAll (fun p => Not (F p)) x <= eps*(x/Real.log x)) atTop

end Young.SignedOrders
