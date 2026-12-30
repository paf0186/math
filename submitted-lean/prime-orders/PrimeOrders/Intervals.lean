import PrimeOrders.GRH

/- A discrete formulation at integral lengths. For n <= x < n+1,
   (x,x+h] and (n,n+h] contain the same integers. -/
open Finset Filter MeasureTheory
open scoped Classical
noncomputable section
namespace Young.PrimeOrders

def sigma (X : Nat) : Real := 1/2 + 1/Real.log X

def line (X : Nat) (t : Real) : Complex :=
  (sigma X : Complex) + (t : Complex) * Complex.I

def amp {q : Nat} [NeZero q] (X : Nat) (chi : DirichletCharacter Complex q)
    (t : Real) : Complex :=
  mangoldtSeries chi (line X t) / (2*(Real.pi : Complex))

def vertical {q : Nat} [NeZero q] (X : Nat) (chi : DirichletCharacter Complex q)
    (y : Nat) : Complex :=
  integral (volume.restrict (Set.Ioc (-(X : Real)) (X : Real)))
    (fun t : Real => amp X chi t / line X t * (y : Complex) ^ line X t)

def psi {q : Nat} (chi : DirichletCharacter Complex q) (y : Nat) : Complex :=
  (Icc 1 y).sum fun n => chi n * (ArithmeticFunction.vonMangoldt n : Complex)

def main {q : Nat} (chi : DirichletCharacter Complex q) (y : Nat) : Complex :=
  if chi = 1 then (y : Complex) else 0

def Perron : Prop :=
  Exists fun C : Real => And (0 < C)
    (Filter.Eventually (fun X : Nat =>
      forall (q : Nat) [NeZero q], Dyadic q -> q <= X ->
      forall (chi : DirichletCharacter Complex q) (y : Nat),
      X/4 <= y -> y <= 5*X ->
      Norm.norm (psi chi y - main chi y - vertical X chi y)
        <= C * Real.log X ^ 3) atTop)

def starts (X : Nat) : Finset Nat := Icc (X/4) (4*X)

def CharacterSI : Prop :=
  Exists fun C : Real => And (0 < C)
    (Filter.Eventually (fun X : Nat =>
      forall (q : Nat) [NeZero q], Dyadic q -> q <= X ->
      forall (chi : DirichletCharacter Complex q) (h : Nat),
      1 <= h -> 100*h^2 <= X ->
      (starts X).sum (fun n =>
        Norm.norm (psi chi (n+h) - psi chi n - main chi h) ^ 2)
        <= C * X * h * Real.log X ^ 7) atTop)

def theta (q a n h : Nat) : Real :=
  ((Ioc n (n+h)).filter fun p =>
    And p.Prime (Nat.ModEq q p a)).sum (fun p => Real.log p)

def Sliding (X q h : Nat) (B : Real) : Prop :=
  forall a : Nat, a < q -> Nat.Coprime a q ->
    (starts X).sum (fun n => (theta q a n h - (h : Real) / Nat.totient q)^2)
      <= B * X * h

def SI : Prop :=
  Exists fun C : Real => And (0 < C)
    (Filter.Eventually (fun X : Nat =>
      forall (q : Nat) [NeZero q], Dyadic q -> q <= X ->
      forall h : Nat, 1 <= h -> 100*h^2 <= X ->
      Sliding X q h (C * Real.log X ^ 7)) atTop)

end Young.PrimeOrders
