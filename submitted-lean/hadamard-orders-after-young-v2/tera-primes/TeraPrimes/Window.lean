import TeraPrimes.Model
import Teravainen.Count

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def Inside (X : Real) (I : Finset Int) : Prop :=
  forall n, n IN I -> X <= (n : Real) /\ (n : Real) <= 3 * X

def Major (X : Real) : Prop :=
  forall I : Finset Int, Inside X I -> X ^ (7 / 12 : Real) <= (I.card : Real) ->
  forall (P : Finset Int) (r : Nat), Progression I P r -> (r : Real) <= cutoff X ->
    |P.sum (delta (cutoff X))| <= (I.card : Real) / cutoff X

structure Window (e X : Real) (I : Finset Int) : Prop where
  shape : exists y z : Nat, I = interval y z
  inside : Inside X I
  lower : X ^ (5/8 + e) <= (I.card : Real)
  upper : (I.card : Real) <= X ^ (1 - e)

end TeraPrimes
