import Signed.Basic

/- Interfaces for Young 2612.10047, Sections 4 to 7.
Here k is the exponent in the packet width. The size of an omitted
set is u+1. A frame chooses an order on each exceptional label pair. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open Finset
open scoped Classical

abbrev Frame (v : Nat) := Equiv (Prod Bool (Fin v)) (Fin (2*v))

structure Labels (q L v : Nat) where
  tau : Equiv.Perm (Label q L v)
  frame : Frame v
  free : Free tau
  ord : forall s i b, tau (.inl (s,i,b)) = .inl (!s,i,b)
  exc : forall s i, tau (.inr (frame (s,i))) = .inr (frame (!s,i))
  swap : forall i s b S, (fun x => ordinary i s b S (tau x)) = ordinary i (!s) b S

variable {q L v n d u : Nat}

def cross (a : Frame v) (g : Vec (Fin (2*v))) (i j : Fin v) : Int :=
  codeg g (a (false,i)) (a (true,j))

structure OneSide (a : Frame v) (g : Vec (Fin (2*v))) : Prop where
  pure : Pure v g
  pos : forall S, 0 <= g S
  total : Even (univ.sum g)
  points : forall x, Even (deg g x)
  halves : forall i, deg g (a (false,i)) + deg g (a (true,i)) = univ.sum g
  same : forall s i j, Even (codeg g (a (s,i)) (a (s,j)))
  diag : forall i, Even (cross a g i i)
  symm : forall i j, Even (cross a g i j - cross a g j i)
  margins : forall i, Even (univ.sum (cross a g i))

def initialDefect (a : Labels q L v) (f : Fin q -> Arrays (Fin L))
    (g : Vec (Fin (2*v))) : Counts (Label q L v) :=
  groups f + (extra g + relabel a.tau (extra g))

structure Seed (q L v n u d : Nat) where
  labels : Labels q L v
  f : Fin q -> Arrays (Fin L)
  g : Vec (Fin (2*v))
  good : forall i, Good (u+1) (8*d*L) (f i)
  equal : forall i, f i false = f i true
  diag : forall i b, Even (deg (f i false b) b)
  side : OneSide labels.frame g
  small : mass g <= 8*d*L
  rows : Realized n (8*n*d) labels.tau (initialDefect labels f g)

def ThreeSquares (k : Nat) : Prop :=
  Exists fun a : Nat => Exists fun b : Nat => Exists fun c : Nat => a^2+b^2+c^2 = k

def StartGoal : Prop :=
  PairGoal -> AddGoal ->
  forall {x k n e u Q : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k 10 n e u Q -> 10 <= Real.log u -> ThreeSquares (u+1) ->
    Exists fun d : Nat => Odd d /\ d <= (D k*e)^4 /\
      Nonempty (Seed (Q-1) (D k*e) (D k*e-u) n u d)

def CorrectGoal : Prop :=
  Exists fun C : Nat => forall {x k n e u Q d : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k 10 n e u Q -> Odd d -> d <= (D k*e)^4 ->
    forall a : Seed (Q-1) (D k*e) (D k*e-u) n u d,
    Exists fun m : Nat => m <= C*(B k)^2*(D k*e)^14 /\
    Exists fun F : Counts (Label (Q-1) (D k*e) (D k*e-u)) =>
      Realizes n (8*n*m) F /\
        initialDefect a.labels a.f a.g + (F + relabel a.labels.tau F) = 0

def SignedWidthGoal : Prop :=
  Exists fun C : Nat => forall {x k n e u Q : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k 10 n e u Q -> 10 <= Real.log u -> ThreeSquares (u+1) ->
    Exists fun d : Nat => Odd d /\ d <= C*(B k)^2*(D k*e)^14 /\
    Exists fun tau : Equiv.Perm (Label (Q-1) (D k*e) (D k*e-u)) =>
      Free tau /\ Width n (4*d) tau

end Young.Eight.Rows.Signed
