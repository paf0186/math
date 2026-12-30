import PrimeOrders.Primes.Counting
import PrimeOrders.Valuation

/- The initial blocks X < b are omitted from both tests. Eligibility
   uses exactly one application of the original test. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

def InScale (d : Mode) (X p r : Nat) : Prop :=
  Grid d X r /\ r < p /\ p <= 2*r

def onGridFills (d : Mode) (X q : Nat) :=
  (fills q (cutoff d X) ((X : Real)^(1/10 : Real))).filter fun p =>
    Exists fun r : Nat => InScale d X p r

def firstFills (X : Nat) := onGridFills .original X (modulus X)

def hits (d : Mode) (X m : Nat) (T : Finset Nat) : Prop :=
  Exists fun p : Nat => Membership.mem T p /\ Dvd.dvd p m /\
    Exists fun r : Nat => InScale d X p r /\ pass (standard X r) (m/p)

def succeeds (b : Nat) (d : Mode) (T : Nat -> Finset Nat) (P : Nat) : Prop :=
  Exists fun j : Nat => Exists fun m : Nat => Exists fun X : Nat =>
    1 <= j /\ Odd m /\ P = 2^j*m+1 /\ Dyadic X /\ b <= X /\
    X <= m /\ m < 2*X /\ hits d X m (T X)

def originalTest (b : Nat) := succeeds b .original firstFills

def eligibleFills (b : Nat) (d : Mode) (X : Nat) :=
  (onGridFills d X 8).filter (originalTest b)

def missed (b : Nat) (d : Mode) (P : Nat) : Prop :=
  Not (succeeds b d (eligibleFills b d) P)

def Matches (F : Nat -> Prop) (d : Mode) : Prop :=
  GlobalUpper F (rate d) /\
  (Exists fun c : Real => 0 < c /\ Filter.Eventually (fun x : Real =>
    c*x/Real.log x * rate d x <= countAll F x) atTop) /\
  (forall j : Nat, 1 <= j -> FixedLower F (rate d) j)

def Misses (d : Mode) : Prop :=
  Filter.Eventually (fun b : Nat => Matches (missed b d) d) atTop

def fails (P : Nat) : Prop :=
  Not (EveryValuation P) \/ Not (H (64*P)) \/
    (Dvd.dvd 4 (P-1) /\ Not (H (16*P))) \/ (Dvd.dvd 8 (P-1) /\ Not (H (4*P)))

def Uniform : Prop :=
  Filter.Eventually (fun b : Nat =>
    Exists fun C : Real => Exists fun c0 : Real => 0 < C /\ 0 < c0 /\
    Filter.Eventually (fun x : Real => forall j : Nat, 1 <= j ->
      (2 : Real)^j <= c0*Real.sqrt x/Real.log x ->
      0 < countAt (fun _ => True) x j /\
      countAt (missed b .extended) x j <=
        C*rate .extended x * countAt (fun _ => True) x j) atTop) atTop

end Young.PrimeOrders.Primes
