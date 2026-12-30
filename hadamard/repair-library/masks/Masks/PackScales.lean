import Masks.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Masks

open Finset
open scoped BigOperators

noncomputable section

def maskScale (n : ℕ) : ℝ := n / Real.log n

def bandRadius (r j : ℕ) : ℕ := 2 ^ j * r

def bandScale (n R : ℕ) : ℝ := R / maskScale n

def bandCoefficient (n R : ℕ) : ℝ :=
  192 * Real.log (4 * bandScale n R) / bandScale n R

def bandRemainder (n R : ℕ) : ℝ :=
  maskScale n ^ 2 / bandScale n R + 4 * (n : ℝ) ^ (7 / 4 : ℝ)

/-- Uniform block sizes in the bands of density at least the inverse cube of their scale. -/
def BandChoices : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 < n → PowTwo n →
    ∀ (R : ℕ) (p : ℝ), 1 ≤ bandScale n R → R ≤ 2 * n →
      (bandScale n R)⁻¹ ^ 3 ≤ p → p ≤ 1 →
      ∃ l a b : ℕ, PowTwo l ∧ PowTwo a ∧ PowTwo b ∧ l * a * b = n ∧
        (b : ℝ) ≤ p * R / 4 ∧ (a : ℝ) ≤ R * (p / 4) ^ b ∧
        4 * (n : ℝ) / (b * R) ≤ bandCoefficient n R ∧
        2 * (n : ℝ) ^ 2 / a ≤ 4 * (n : ℝ) ^ (7 / 4 : ℝ)

/-- The central square and the two orientations of each band have a total charge
bounded by a constant times the squared scale, plus at most half the edge count. -/
def BandSummation : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 < n ∧
    ∃ r J : ℕ, maskScale n ≤ r ∧ n ≤ bandRadius r J ∧ bandRadius r J ≤ 2 * n ∧
      2 * (∑ j ∈ range J, bandCoefficient n (bandRadius r (j + 1))) ≤ 1 / 2 ∧
      (r : ℝ) ^ 2 + 2 * (∑ j ∈ range J, bandRemainder n (bandRadius r (j + 1))) ≤
        B * maskScale n ^ 2

end
end Masks
