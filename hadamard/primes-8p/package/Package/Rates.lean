import Package.Hits

/- The factor 66-u is the inverse of u modulo 64 for u = 1 modulo 8.
   A filter contains all eligible divisors retained at one fixed
   residue of the target odd integer. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.SignedOrders
open PrimeOrders PrimeOrders.Primes

def factorRate (x : Real) : Real :=
  (Real.log (Real.log x) / Real.log x) ^ (3/16 : Real)

def rateFills (b : Nat) (i : Fin 32) (X : Nat) : Finset Nat :=
  (eligibleFills b .extended X).filter fun p =>
    Safe ((2*i.val+1)*(66-p%64))

def RateMass (b : Nat) (i : Fin 32) : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun X : Nat =>
    Real.exp (-massT (rateFills b i X)) <= C*factorRate X) atTop

def RateOdd (F : Nat -> Prop) : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun x : Nat =>
    (((Icc 1 x).filter fun m => Odd m /\ Not (F m)).card : Real) <=
      C*x*factorRate x) atTop

def RatePrime (F : Nat -> Prop) : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun x : Real =>
    countAll (fun p => Not (F p)) x <= C*(x/Real.log x)*factorRate x) atTop

def ClassHit (b : Nat) (i : Fin 32) (m : Nat) : Prop :=
  Exists fun X : Nat => Dyadic X /\ b <= X /\ X <= m /\ m < 2*X /\
    PrimeOrders.Primes.hits Mode.extended X m (rateFills b i X)

end Young.SignedOrders
