import Statements

/- The restriction of DirichletLNonvanishingRightOfHalf at cd181234
   to power-of-two moduli. No primitivity condition. -/
namespace Young.PrimeOrders

def Dyadic (q : Nat) : Prop := Exists fun k : Nat => q = 2^k

def G : Prop :=
  forall (q : Nat) [NeZero q], Dyadic q ->
    forall (chi : DirichletCharacter Complex q) (s : Complex),
    1/2 < s.re -> Or (Ne chi 1) (Ne s 1) -> Ne (chi.LFunction s) 0

theorem dyadicG (all : DirichletLNonvanishingRightOfHalf) : G :=
  fun q _ _ => all q

noncomputable def mangoldtSeries {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) (s : Complex) : Complex :=
  -deriv chi.LFunction s / chi.LFunction s

/-- Equation (2), uniformly away from the possible pole. -/
def LogDerivativeBound : Prop :=
  Exists fun C : Real => And (0 < C)
    (forall (q : Nat) [NeZero q], Dyadic q ->
      forall (chi : DirichletCharacter Complex q) (d : Real),
      0 < d -> d <= 1/4 -> forall s : Complex,
      1/2+d <= s.re -> s.re <= 2 -> 1/4 <= Norm.norm (s-1) ->
      Norm.norm (mangoldtSeries chi s) <= C * Real.log (q*(3+|s.im|)) / d^2)

end Young.PrimeOrders
