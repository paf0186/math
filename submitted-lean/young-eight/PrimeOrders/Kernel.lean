import PrimeOrders.Intervals

open Filter MeasureTheory
noncomputable section
namespace Young.PrimeOrders

def band (X : Nat) : Measure Real :=
  volume.restrict (Set.Ioc (-(X : Real)) (X : Real))

def weight {q : Nat} [NeZero q] (X : Nat) (U : Real) (chi : DirichletCharacter Complex q)
    (t : Real) : Complex :=
  amp X chi t / (line X t + (U : Complex))

def wave (X : Nat) (f : Real -> Complex) (x : Real) : Complex :=
  integral (band X) fun t : Real => f t * (x : Complex) ^ line X t

/-- A bound for the square integral of the common multiplier. -/
def Energy : Prop :=
  Exists fun C : Real => And (0 < C)
    (Filter.Eventually (fun X : Nat =>
      forall (q : Nat) [NeZero q], Dyadic q -> q <= X ->
      forall (chi : DirichletCharacter Complex q) (U : Real), 0 < U ->
      And (Continuous (weight X U chi))
        (integral (band X) (fun t => Norm.norm (weight X U chi t)^2)
          <= C * Real.log X ^ 6 / U)) atTop)

/-- Resolving 1/s as 1/(s+U) plus U/(s*(s+U)). -/
def Difference : Prop :=
  forall (X : Nat), 4 <= Real.log X ->
  forall (q : Nat) [NeZero q], Dyadic q ->
  forall (chi : DirichletCharacter Complex q) (U : Real), 0 < U ->
  forall (n h : Nat), 0 < n -> 0 < h ->
    let F := wave X (weight X U chi)
    vertical X chi (n+h) - vertical X chi n =
      F ((n : Real)+h) - F (n : Real) + (U : Complex) *
        integral (volume.restrict (Set.Ioc (0 : Real) (h : Real)))
          (fun v : Real => F ((n : Real)+v) / (((n : Real)+v : Real) : Complex))

end Young.PrimeOrders
