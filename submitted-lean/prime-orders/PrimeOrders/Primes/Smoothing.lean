import PrimeOrders.Primes.Counting

/- The smoothed character count and the uniformity needed for its use.
   All transforms and line integrals are over Lebesgue measure. -/
open Filter Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

def Weight (w : Real -> Real) : Prop :=
  (forall n : Nat, ContDiff Real n w) /\ HasCompactSupport w /\
  (forall y : Real, Membership.mem (tsupport w) y -> 1/2 < y /\ y < 1) /\
  (forall y : Real, 0 <= w y) /\ integral volume w = 1

def verticalPoint (b t : Real) : Complex := (b : Complex) + (t : Complex)*Complex.I

def abscissa (x : Real) : Real := 1/2 + 1/Real.log x

def transform (w : Real -> Real) (b t : Real) : Complex :=
  integral (volume.restrict (Set.Ioi (0 : Real))) fun y =>
    (w y : Complex) * (y : Complex)^(verticalPoint b t - 1)

def Decay (A : Real) (f : Real -> Complex) : Prop :=
  ContDiff Real 2 f /\ forall t : Real,
    Norm.norm (f t) <= A/(1+|t|)^2 /\
    Norm.norm (deriv f t) <= A/(1+|t|)^2 /\
    Norm.norm (deriv (deriv f) t) <= A/(1+|t|)^2

def twisted {q : Nat} [NeZero q] (chi : DirichletCharacter Complex q)
    (x : Real) (f : Real -> Complex) (t : Real) : Complex :=
  mangoldtSeries chi (verticalPoint (abscissa x) t) * f t *
    Complex.exp (Complex.I * (t : Complex) * (Real.log x : Complex))

def psiSmooth {q : Nat} (chi : DirichletCharacter Complex q)
    (x : Real) (w : Real -> Real) : Complex :=
  (Icc 1 (Nat.floor x)).sum fun n =>
    (ArithmeticFunction.vonMangoldt n : Complex) * chi n * (w (n/x) : Complex)

def thetaSmooth (x : Real) (q a : Nat) (w : Real -> Real) : Real :=
  ((Icc 1 (Nat.floor x)).filter fun n => n.Prime /\ Nat.ModEq q n a).sum
    fun n => Real.log n * w (n/x)

def LocalPoles : Prop :=
  Exists fun C : Real => 0 < C /\ forall (q : Nat) [NeZero q], Dyadic q ->
    forall (chi : DirichletCharacter Complex q) (k : Int),
    let L := Real.log ((q : Real)*(3+|(k : Real)|))
    Exists fun Z : Multiset Complex =>
      (Z.card : Real) <= C*L /\
      (forall z : Complex, Membership.mem Z z -> z.re <= 1/2) /\
      forall s : Complex, 1/2 < s.re -> s.re <= 3/4 -> |s.im-k| <= 1 ->
        Norm.norm (mangoldtSeries chi s + (Z.map fun z => 1/(s-z)).sum) <= C*L

def MellinShift : Prop :=
  forall w : Real -> Real, Weight w ->
    (Exists fun A : Real => 0 < A /\ forall b : Real, 1/2 <= b -> b <= 2 ->
      Decay A (transform w b)) /\
    forall x : Real, Real.exp 4 <= x ->
    forall (q : Nat) [NeZero q], Dyadic q -> (q : Real) <= x ->
    forall chi : DirichletCharacter Complex q,
      let f := twisted chi x (transform w (abscissa x))
      Integrable f volume /\
      psiSmooth chi x w = (if chi = 1 then (x : Complex) else 0) +
        ((x^(abscissa x)/(2*Real.pi) : Real) : Complex) * integral volume f

def PoleIntegral : Prop :=
  Exists fun C : Real => 0 < C /\ forall x : Real, Real.exp 4 <= x ->
    forall (q : Nat) [NeZero q], Dyadic q -> (q : Real) <= x ->
    forall (chi : DirichletCharacter Complex q) (A : Real) (f : Real -> Complex),
      0 < A -> Decay A f -> Integrable (twisted chi x f) volume ->
        Norm.norm (integral volume (twisted chi x f)) <= C*A*Real.log x

def SmoothCount : Prop :=
  forall w : Real -> Real, Weight w -> Exists fun C : Real => 0 < C /\
    Filter.Eventually (fun x : Real => forall q a : Nat,
      Dyadic q -> (q : Real) <= x -> Nat.Coprime a q ->
        |thetaSmooth x q a w - x / q.totient| <= C*Real.sqrt x*Real.log x) atTop

end Young.PrimeOrders.Primes
