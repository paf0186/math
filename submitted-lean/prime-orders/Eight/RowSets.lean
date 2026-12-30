import Eight.Construction
import Eight.Positive

/- Young 2612.10047, Lemma 5.1 and Section 7.2. -/
namespace Young.Eight.Rows
open Finset
open scoped Classical

abbrev Vec (X : Type) := Finset X -> Int

variable {X : Type} [DecidableEq X]

def basis (s : Finset X) : Vec X := fun t => if s = t then 1 else 0

def rect (U : Finset X) (a x b y : X) : Vec X :=
  basis (insert a (insert b U)) - basis (insert x (insert b U)) -
  basis (insert a (insert y U)) + basis (insert x (insert y U))

def third (V : Finset X) (a x b y c z : X) : Vec X :=
  rect (insert c V) a x b y - rect (insert z V) a x b y

def Fresh (U : Finset X) (l : List X) : Prop :=
  l.Nodup /\ forall a, Membership.mem l a -> Not (Membership.mem U a)

variable [Fintype X]

def mass (f : Vec X) : Nat := univ.sum fun s => (f s).natAbs

def Pure (k : Nat) (f : Vec X) : Prop := forall (s : Finset X), Ne (f s) 0 -> s.card = k

def deg (f : Vec X) (x : X) : Int :=
  univ.sum fun s => if Membership.mem s x then f s else 0

def codeg (f : Vec X) (x y : X) : Int :=
  univ.sum fun s => if Membership.mem s x /\ Membership.mem s y then f s else 0

def ZeroDeg (f : Vec X) : Prop := forall x, deg f x = 0

def EvenPairs (f : Vec X) : Prop := forall x y, Ne x y -> Even (codeg f x y)

structure Budget {V : Type} [AddCommGroup V] (P : Nat -> V -> Prop) : Prop where
  zero : P 0 0
  add : forall {i j f g}, P i f -> P j g -> P (i+j) (f+g)
  mono : forall {i j f}, i <= j -> P i f -> P j f

def Rectangles (C : Nat) : Prop :=
  forall {X : Type} [DecidableEq X] [Fintype X] {k : Nat},
    3 <= k -> k + 3 <= Fintype.card X ->
    forall (P : Nat -> Vec X -> Prop), Budget P ->
    (forall (U : Finset X) a x b y, U.card + 2 = k -> Fresh U [a,x,b,y] ->
      Both P 1 (rect U a x b y)) ->
    forall f, Pure k f -> ZeroDeg f -> P (C*k^2*mass f) f

def Doubles (C : Nat) : Prop :=
  forall {X : Type} [DecidableEq X] [Fintype X] {k : Nat},
    3 <= k -> k + 3 <= Fintype.card X ->
    forall (P : Nat -> Vec X -> Prop), Budget P ->
    (forall (U : Finset X) a x b y, U.card + 2 = k -> Fresh U [a,x,b,y] ->
      Both P 1 (rect U a x b y + rect U a x b y)) ->
    (forall (V : Finset X) a x b y c z, V.card + 3 = k -> Fresh V [a,x,b,y,c,z] ->
      Both P 1 (third V a x b y c z)) ->
    forall f, Pure k f -> ZeroDeg f -> EvenPairs f -> P (C*k^3*mass f) f

def Differences : Prop :=
  Exists fun C => Rectangles C /\ Doubles C

noncomputable def antisym (f : Vec X) : Counts X := fun p =>
  f (univ.filter p) - f (univ.filter fun i => Not (p i))

def Cycle : Prop :=
  forall {n k x : Nat}, 2 <= k -> Packets x k -> Odd n -> 7 <= n -> n <= x ->
    forall {X : Type} [DecidableEq X] [Fintype X], Fintype.card X = 2*n ->
    (forall (U : Finset X) a r b y, U.card + 2 = n -> Fresh U [a,r,b,y] ->
      Both (Units n (8*n*B k)) 16 (antisym (rect U a r b y + rect U a r b y))) /\
    (forall (V : Finset X) a r b y c z, V.card + 3 = n -> Fresh V [a,r,b,y,c,z] ->
      Both (Units n (8*n*B k)) 13 (antisym (third V a r b y c z)))

end Young.Eight.Rows
