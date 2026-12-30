import PrimeOrders.Primes.Grids

/- Prime samples and divisor counts for the primes paper. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

def sample (X j : Nat) : Finset Nat :=
  (Ico X (2*X)).filter fun m => Odd m /\ Nat.Prime (2^j*m+1)

def avoids (A T : Finset Nat) : Finset Nat :=
  A.filter fun m => forall r : Nat, Membership.mem T r -> Not (Dvd.dvd r m)

def massT (T : Finset Nat) : Real :=
  T.sum fun r => 1 / ((r : Real)-1)

def fills (q : Nat) (y z : Real) : Finset Nat :=
  (Ioc (Nat.floor y) (Nat.floor z)).filter fun r =>
    r.Prime /\ Dvd.dvd q (r-1)

def ReciprocalEstimate : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun y : Real =>
    forall z : Real, y <= z -> forall q : Nat, Dyadic q -> (q : Real) <= Real.log y ->
      |massT (fills q y z) - (Real.log (Real.log z) - Real.log (Real.log y)) /
        q.totient| <= C / Real.log y) atTop

def SieveSet (X : Nat) (T : Finset Nat) : Prop :=
  forall r : Nat, Membership.mem T r ->
    r.Prime /\ Dvd.dvd 8 (r-1) /\ (r : Real) <= (X : Real)^(1/10 : Real)

def boundary (X i : Nat) : Real := (X : Real)^(1/(10*4^i) : Real)

def bandPrimes (X i : Nat) (T : Finset Nat) :=
  T.filter fun r : Nat => boundary X (i+1) < r /\ (r : Real) <= boundary X i

def BandConditions (X : Nat) (T : Finset Nat) : Prop :=
  SieveSet X T /\ (forall r : Nat, Membership.mem T r -> Real.log X^400 < r) /\
  (forall i : Nat, massT (bandPrimes X i T) <= 2/5)

def divisorRange (X : Nat) : Finset Nat :=
  (Icc 1 (Nat.floor ((X : Real)^(46/100 : Real)))).filter fun d => Odd d /\ Squarefree d

def discrepancy (X : Nat) (A : Finset Nat) (t : Real) :=
  (divisorRange X).sum fun d =>
    |((A.filter fun m => Dvd.dvd d m).card : Real) - t / d.totient|

def BandSieve : Prop :=
  Exists fun c : Real => Exists fun C : Real => 0 < c /\ 0 < C /\
    Filter.Eventually (fun X : Nat => forall T : Finset Nat, BandConditions X T ->
      forall (A : Finset Nat) (t : Real), 0 <= t ->
      c*t*Real.exp (-massT T) - discrepancy X A t <= ((avoids A T).card : Real) /\
      ((avoids A T).card : Real) <= C*t*Real.exp (-massT T) + discrepancy X A t) atTop

def Distribution : Prop :=
  Exists fun c : Real => Exists fun C : Real => 0 < c /\ 0 < C /\
    Filter.Eventually (fun X : Nat => forall j : Nat, 1 <= j ->
      (2 : Real)^j <= Real.log X^3 ->
      Exists fun t : Real => c*X/Real.log X <= t /\ t <= C*X/Real.log X /\
        discrepancy X (sample X j) t <= C*X/Real.log X^6) atTop

def UpperSieve : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun X : Nat =>
    forall j : Nat, 1 <= j -> forall T : Finset Nat, SieveSet X T ->
      ((avoids (sample X j) T).card : Real) <= C*X/Real.log X * Real.exp (-massT T)) atTop

def rate (d : Mode) (x : Real) : Real :=
  match d with
  | .original => Real.log x ^ (-1/40 : Real)
  | .extended => (Real.log (Real.log x)/Real.log x)^(1/4 : Real)

def initialRate (x : Real) : Real := Real.exp (-2*Real.sqrt (Real.log (Real.log x)))

def Exact (j p : Nat) : Prop :=
  Exists fun m : Nat => Odd m /\ p = 2^j*m+1

def oddPrimes (x : Real) := (Young.Results.primes (Nat.floor x)).filter Odd

def countAll (F : Nat -> Prop) (x : Real) : Real :=
  ((oddPrimes x).filter F).card

def countAt (F : Nat -> Prop) (x : Real) (j : Nat) : Real :=
  countAll (fun p => Exact j p /\ F p) x

def blockCount (F : Nat -> Prop) (X j : Nat) : Real :=
  ((sample X j).filter fun m => F (2^j*m+1)).card

def BlockUpper (F : Nat -> Prop) (f : Real -> Real) : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun X : Nat => Dyadic X ->
    forall j : Nat, 1 <= j -> blockCount F X j <= C*X/Real.log X * f X) atTop

def BlockLower (F : Nat -> Prop) (f : Real -> Real) (j : Nat) : Prop :=
  Exists fun c : Real => 0 < c /\ Filter.Eventually (fun X : Nat => Dyadic X ->
    c*X/Real.log X * f X <= blockCount F X j) atTop

def GlobalUpper (F : Nat -> Prop) (f : Real -> Real) : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun x : Real =>
    countAll F x <= C*x/Real.log x * f x /\
    forall j : Nat, 1 <= j -> (2 : Real)^j <= Real.sqrt x ->
      countAt F x j <= C*(x/2^j)/Real.log x * f x) atTop

def FixedLower (F : Nat -> Prop) (f : Real -> Real) (j : Nat) : Prop :=
  Exists fun c : Real => 0 < c /\ Filter.Eventually (fun x : Real =>
    c*x/Real.log x * f x <= countAt F x j) atTop

def SumBlocks : Prop :=
  forall (F : Nat -> Prop) (d : Mode),
    (BlockUpper F (rate d) -> GlobalUpper F (rate d)) /\
    (forall j : Nat, 1 <= j -> BlockLower F (rate d) j -> FixedLower F (rate d) j)

def SummableMisses : Prop :=
  forall F : Nat -> Prop, BlockUpper F initialRate ->
    Summable fun p : Nat => if p.Prime /\ F p then 1 / (p : Real) else 0

def SampleLower : Prop :=
  Exists fun c : Real => Exists fun c0 : Real => 0 < c /\ 0 < c0 /\
    Filter.Eventually (fun x : Real => forall j : Nat, 1 <= j ->
      (2 : Real)^j <= c0*Real.sqrt x/Real.log x ->
      c*(x/2^j)/Real.log x <= countAt (fun _ => True) x j) atTop

end Young.PrimeOrders.Primes
