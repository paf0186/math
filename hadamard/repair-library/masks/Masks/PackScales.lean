import Masks.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Masks

open Finset
open scoped BigOperators

noncomputable section

def maskScale (n : Nat) : Real := n / Real.log n

def bandRadius (r j : Nat) : Nat := 2 ^ j * r

def bandScale (n R : Nat) : Real := R / maskScale n

def bandCoefficient (n R : Nat) : Real :=
  192 * Real.log (4 * bandScale n R) / bandScale n R

def bandRemainder (n R : Nat) : Real :=
  maskScale n ^ 2 / bandScale n R + 4 * (n : Real) ^ (7 / 4 : Real)

/-- Block sizes for a band of density at least the inverse cube of its scale. -/
def BandChoiceAt (n : Nat) : Prop :=
  forall (R : Nat) (p : Real), 1 <= bandScale n R -> R <= 2 * n ->
    (1 / bandScale n R) ^ 3 <= p -> p <= 1 ->
    exists l a b : Nat, PowTwo l /\ PowTwo a /\ PowTwo b /\ l * a * b = n /\
      (b : Real) <= p * R / 4 /\ (a : Real) <= R * (p / 4) ^ b /\
      4 * (n : Real) / (b * R) <= bandCoefficient n R /\
      2 * (n : Real) ^ 2 / a <= 4 * (n : Real) ^ (7 / 4 : Real)

/-- Uniform block choices for every sufficiently large order that is a power of two. -/
def BandChoices : Prop :=
  exists N : Nat, forall n : Nat, N <= n -> 1 < n -> PowTwo n -> BandChoiceAt n

/-- The central square and the two orientations of each band have a total charge
bounded by a constant times the squared scale, plus at most half the edge count. -/
def BandSummation : Prop :=
  exists B : Real, 0 < B /\ exists N : Nat, forall n : Nat, N <= n -> 1 < n /\
    exists r J : Nat, maskScale n <= r /\ n <= bandRadius r J /\ bandRadius r J <= 2 * n /\
      2 * ((range J).sum (fun j => bandCoefficient n (bandRadius r (j + 1)))) <= 1 / 2 /\
      (r : Real) ^ 2 + 2 * ((range J).sum (fun j => bandRemainder n (bandRadius r (j + 1)))) <=
        B * maskScale n ^ 2

end
end Masks
