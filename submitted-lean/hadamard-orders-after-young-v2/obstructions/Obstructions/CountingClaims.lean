import Obstructions.Basic

namespace Obstructions

structure CountLemmas : Prop where
  finite : forall {D : Set Real}, D.Finite -> Sparse D
  mono : forall {A B : Set Real}, Sparse B -> (forall x, Membership.mem A x -> Membership.mem B x) -> Sparse A
  union : forall {A B : Set Real}, Sparse A -> Sparse B -> Sparse {x | Or (Membership.mem A x) (Membership.mem B x)}
  family : forall {I : Type} [Fintype I] (A : I -> Set Real),
    (forall i, Sparse (A i)) -> Sparse {x | exists i, Membership.mem (A i) x}
  image : forall {k : Nat} (D : Fin k -> Set Real) (E : Set Real)
    (f : (Fin k -> Real) -> Real) (K : Fin k -> Real),
    (forall i, Sparse (D i)) -> (forall i, 1 <= K i) ->
    (forall y, Membership.mem E y ->
      exists x, f x = y /\ forall i, Membership.mem (D i) (x i) /\ x i <= K i * (1 + y)) ->
    Sparse E
  linear : forall (D : Set Real) (a b : Real), Sparse D -> 0 < a ->
    Sparse (Set.image (fun x => a * x + b) D)
  no_basis : forall D : Set Real, Sparse D -> (forall x, Membership.mem D x -> 0 <= x) ->
    forall k M : Nat, exists n : Nat, M <= n /\
      forall j : Nat, j <= k -> forall v : Fin j -> Real, (forall i, Membership.mem D (v i)) ->
        Ne (Finset.univ.sum v) (n : Real)

end Obstructions
