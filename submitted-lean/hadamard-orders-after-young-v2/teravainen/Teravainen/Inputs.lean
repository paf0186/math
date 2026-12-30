import WithBV.Review.Lemma1.Tera

/-! Inputs from Teravainen, arXiv:2610.03707v2, Sections 6.1 and 7. -/

open Finset Review.Lemma1
noncomputable section
namespace Teravainen

abbrev Vertex (k : Nat) := Fin k -> Bool
abbrev Cube (k : Nat) := Prod Int (Fin k -> Int)

def seg (X H : Real) : Finset Int := Ioc (Int.floor X) (Int.floor (X + H))

def cubes (k : Nat) (S : Finset Int) : Finset (Cube k) :=
  ((S.product (Fintype.piFinset fun _ : Fin k => S)).image
    (fun p => (p.1, fun i => p.2 i - p.1))).filter
    fun p => forall v : Vertex k, Membership.mem S (vtx p.1 p.2 v)

def mix {k : Nat} (S : Finset Int) (F : Vertex k -> Int -> Real) : Real :=
  (cubes k S).sum fun p => univ.prod fun v => F v (vtx p.1 p.2 v)

def cutoff (X : Real) : Real := Real.exp (Real.log X ^ (1 / 10 : Real))

def model (w : Real) (n : Int) : Real := cramer w n.toNat

def delta (w : Real) (n : Int) : Real :=
  ArithmeticFunction.vonMangoldt n.toNat - model w n

def complexify (f : Int -> Real) (n : Int) : Complex := (f n : Complex)

/-- T Lemma 6.2, (6.7), for q = 1. Multiply by the cube count and
absorb exp(-c log(X)^(4/5)) in 1/w using w <= cutoff X. -/
def MixedModels : Prop :=
  forall k : Nat, 2 <= k -> forall e : Real, 0 < e ->
  exists C : Real, 0 < C /\ exists X0 : Real, 3 <= X0 /\
    forall (X : Real) (x : Int) (N : Nat) (w z : Real),
      X0 <= X -> X <= (x : Real) + 1 -> (x : Real) + N <= 3 * X ->
      X ^ (1 / 2 + e) <= (N : Real) -> (N : Real) <= X ^ (1 - e) ->
      2 <= w -> w <= z -> z <= cutoff X ->
      exists B : Real, forall choice : Vertex k -> Bool,
        let S := Ioc x (x + (N : Int))
        |mix S (fun v => model (if choice v then z else w)) - B| <=
          (C / w) * (cubes k S).card

/-- T Proposition 7.2, (7.14) to (7.16), with the exceptional case
excluded using the port's GRH theorem. Only large X are required. -/
def CutoffAt (k : Nat) (e : Real) : Prop :=
  exists c : Real, 0 < c /\ exists C : Real, 0 < C /\
    exists X0 : Real, 3 <= X0 /\ forall X H : Real,
      X0 <= X -> X ^ (5 / 8 + e) <= H -> H <= X ^ (1 - e) ->
      normI k X H (complexify (delta (cutoff X))) <= C * Real.exp (-(Real.log X ^ c))

def MaximalCutoff : Prop :=
  forall k : Nat, 2 <= k -> forall e : Real, 0 < e -> e < 3 / 16 -> CutoffAt k e

end Teravainen
