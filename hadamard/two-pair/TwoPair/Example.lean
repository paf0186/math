module

public import TwoPair.Sequences
public import Mathlib.Data.ZMod.Defs

/-!
# Strictness of the two-pair condition

A complementary quadruple on ℤ/11ℤ. The first two words have constant
reversal mask at zero. The last two have the same nonconstant mask there.
Even with independent choices of centre, no triple has the same mask.
-/

@[expose] public section

namespace TwoPair

/-- Negative positions in the four words, indexed from zero. -/
def words.negatives (i : Fin 4) : List (ZMod 11) :=
  match i.val with
  | 0 => [3, 5, 6, 8]
  | 1 => [3, 4, 7, 8]
  | 2 => [5, 6, 10]
  | _ => [3, 5, 6, 8, 10]

/-- The signs of the example. -/
def words (i : Fin 4) (x : ZMod 11) : ℤ :=
  if x ∈ words.negatives i then -1 else 1

/-- The example meets the hypotheses of the two-pair construction. -/
theorem example_hyp : Hyp (0 : ZMod 11) words := by
  constructor <;> decide +kernel

/-- The reversal mask after moving the origin to `c`. -/
def profile (i : Fin 4) (c x : ZMod 11) : ℤ :=
  words i (c + x) * words i (c - x)

/-- No three distinct words have coincident reversal masks, even after
independently translating the three words. -/
theorem example_strict : ∀ (i j k : Fin 4), i ≠ j → i ≠ k → j ≠ k →
    ∀ (a b : ZMod 11), (∀ x, profile i a x = profile j b x) →
    ∀ (c : ZMod 11), ¬ (∀ x, profile i a x = profile k c x) := by
  decide +kernel

end TwoPair
