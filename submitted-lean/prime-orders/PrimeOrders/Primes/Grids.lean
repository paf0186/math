import PrimeOrders.Cofactors
import Eight.PacketGrowth

/- Scales and interval hypotheses of the primes paper. The block X is an
   integer. The scale X / R in the integral is a real quotient. -/
open Filter Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

inductive Mode where
  | original
  | extended
  deriving DecidableEq

def cutoff (d : Mode) (X : Nat) : Real :=
  match d with
  | .original => Real.exp (Real.log X ^ (9/10 : Real))
  | .extended => Real.log X ^ 4000

def Grid (d : Mode) (X r : Nat) : Prop :=
  Dyadic r /\ cutoff d X <= r /\ ((2 : Real)*r) <= (X : Real)^(1/10 : Real)

def packetIndex (X : Nat) := Classical.choose (Eight.commonPackets (8*X))
def modulus (X : Nat) := Eight.M (packetIndex X)

def stage (X r : Nat) (beta : Real) : Stage :=
  let Y := (r : Real)^beta
  Stage.mk (modulus X) (Nat.floor (Y / Real.log X ^ 4)) Y

def standard (X r : Nat) := stage X r (1/100)

def thetaR (q a : Nat) (x h : Real) : Real :=
  theta q a (Nat.floor x) (Nat.floor (x+h) - Nat.floor x)

def meanSq (N : Real) (q a : Nat) (h : Real) : Real :=
  integral (volume.restrict (Set.Icc (N/3) (3*N))) fun x =>
    (thetaR q a x h - h / q.totient)^2

def FullSI : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun N : Real =>
    forall q a : Nat, Dyadic q -> (q : Real) <= N -> Nat.Coprime a q ->
      forall h : Real, 1 <= h -> h <= N ->
        meanSq N q a h <= C*N*h*Real.log N^6) atTop

def IntegralGrid : Prop :=
  forall (N q h : Nat) (B : Real), 12 <= N -> 1 <= h ->
    (forall a : Nat, a < q -> Nat.Coprime a q ->
      meanSq N q a h <= B*N*h) -> GridSI N q h B

def GridEstimate (d : Mode) (C : Nat) : Prop :=
  Exists fun K : Real => 0 < K /\ Filter.Eventually (fun X : Nat =>
    forall r : Nat, Grid d X r ->
    let N := (X : Real) / r
    let s := standard X r
    forall a : Nat, a < s.q -> Nat.Coprime a s.q ->
      meanSq N s.q a s.h <= K*N*s.h*Real.log X^C) atTop

def PaperSI : Prop := Exists fun C : Nat => GridEstimate .original C

def emptyMass (N : Real) (q : Nat) (h : Real) : Real :=
  (reduced q).sum fun a =>
    (volume {x : Real | N/3 <= x /\ x <= 3*N /\ thetaR q a x h = 0}).toReal

def NE : Prop :=
  Exists fun alpha : Real => 0 < alpha /\ alpha < 1/14 /\
    forall eps : Real, 0 < eps -> Filter.Eventually (fun X : Nat =>
      forall r : Nat, Grid .original X r ->
      let N := (X : Real) / r
      let q := modulus X
      Exists fun h : Real => 1 <= h /\ h <= (r : Real)^alpha /\
        emptyMass N q h <= eps*N*q.totient) atTop

def failed (lo hi : Nat) (s : Stage) :=
  (Icc lo hi).filter fun n => Not (pass s n)

def CofactorBound : Prop :=
  forall C : Nat, Filter.Eventually (fun N : Nat =>
    forall s : Stage, Even N -> Sized N s -> Sized (N/2) s ->
      Real.log N^31 <= s.h -> Real.log N^(C+14) <= s.h ->
      GridSI N s.q s.h (Real.log N^C) ->
      ((failed (N/2) (2*N) s).card : Real) <= 1000*N/Real.log N^4) atTop

def MatrixWidth : Prop :=
  forall beta : Real, 1/100 <= beta -> beta < 1/14 ->
    Filter.Eventually (fun X : Nat => forall r : Nat,
      Grid .extended X r -> Dvd.dvd r X ->
      let N := X / r
      forall n : Nat, N/2 <= n -> n <= 2*N -> Odd n -> pass (stage X r beta) n ->
        Exists fun d : Nat => Odd d /\ Young.R (2*n) (4*d) /\ d*2^(packetIndex X) <= r) atTop

end Young.PrimeOrders.Primes
