import PrimeOrders.Primes.Grids
import Eight.Young91Window

/- Intermediate estimates on blocks of length s.h. Here h denotes the
   possibly nonintegral length occurring in the nonempty interval input. -/
open Finset Filter ZMod
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

def peakSum (N : Nat) (s : Stage) (m : Nat) [NeZero m] : Real :=
  (range (Removal.blocks N s.h)).sum fun t =>
    (univ : Finset (ZMod m)).sup' univ_nonempty fun k =>
      Norm.norm (dft (Removal.kernel s.q s.h (extras s) t) k)^2

def HigherMoment : Prop :=
  forall k : Nat, 2 <= k -> Exists fun C : Real => 0 < C /\
    forall (N : Nat) (s : Stage), Sized N s -> 2 <= Real.log N ->
      Real.log N <= s.h -> s.Y^(4*k+2) <= N ->
      forall (m : Nat) [NeZero m], m = 8*s.h ->
        peakSum N s m <= C * Removal.blocks N s.h * s.Y * (s.h : Real)^(1/(k : Real))

def blockTheta (s : Stage) (n : Nat) : Real :=
  theta s.q (cls s.q n) (base s.h n) s.h

def thin (N : Nat) (s : Stage) (h : Real) :=
  (Icc N (2*N)).filter fun n => blockTheta s n < (s.h : Real) / (8*h)

def thickErrors (N : Nat) (s : Stage) (h : Real) :=
  (Icc N (2*N)).filter fun n => Not (pass s n) /\ (s.h : Real) / (8*h) <= blockTheta s n

def EmptyBlocks : Prop :=
  Exists fun C : Real => 0 < C /\
    forall (N : Nat) (s : Stage), Sized N s -> 2 <= Real.log N ->
      Real.log N <= s.h -> 2 <= s.q ->
      forall h : Real, 1 <= h -> h <= (s.h : Real)/4 ->
        ((thin N s h).card : Real) <= C / s.q.totient * emptyMass N s.q h

def RestrictedEnergy : Prop :=
  Exists fun C : Real => 0 < C /\
    forall (N : Nat) (s : Stage), Sized N s -> 2 <= Real.log N ->
      Real.log N <= s.h -> 0 < rho s ->
      forall h : Real, 1 <= h -> forall (m : Nat) [NeZero m], m = 8*s.h ->
        ((thickErrors N s h).card : Real) <=
          C*s.q*Real.log N*h / ((rho s)^2*s.h) * peakSum N s m

end Young.PrimeOrders.Primes
