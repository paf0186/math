module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Basic

/-!
# Cell tables and the finite identities in the two-pair proof

The design of order `8t` is represented by a square table of `4t` cells per side.
Channels 0–3 carry the even parts of the words, 4–7 the odd parts. All
coefficients and correlations are integers.
-/

@[expose] public section

namespace TwoPair

/-- Eigenvalue of channel `p` under the common reflection. -/
def eps (p : Fin 8) : ℤ := if p.val < 4 then 1 else -1

/-- The two word indices, their signs, and whether to negate the column coordinate. -/
structure Cell where
  e : Fin 4
  o : Fin 4
  a : ℤ
  c : ℤ
  rev : Bool

def Cell.coeff (d : Cell) (p : Fin 8) : ℤ :=
  if p.val = d.e.val then d.a else if p.val = d.o.val + 4 then d.c else 0

/-- The two labels refer to the same pair, and both coefficients are signs. -/
def Cell.Valid (d : Cell) : Prop :=
  d.e.val / 2 = d.o.val / 2 ∧ (d.a = 1 ∨ d.a = -1) ∧ (d.c = 1 ∨ d.c = -1)

instance (d : Cell) : Decidable d.Valid := by unfold Cell.Valid; infer_instance

abbrev Table (n : ℕ) := Fin n → Fin n → Cell

/-- Sum of products of coefficients in block rows `i` and `k`. The flag selects
columns of equal direction (`true`) or opposite direction (`false`). -/
def weight {n : ℕ} (T : Table n) (i k : Fin n) (p q : Fin 8) (same : Bool) : ℤ :=
  ∑ j : Fin n, if ((T i j).rev == (T k j).rev) = same then
    (T i j).coeff p * (T k j).coeff q else 0

/-- The two finite coefficient identities in Lemma 2, together with the sign test. -/
structure Certified {n : ℕ} (T : Table n) (t : ℤ) : Prop where
  valid (i j : Fin n) : (T i j).Valid
  plus (i k : Fin n) (p q : Fin 8) :
    weight T i k p q true + eps p * eps q * weight T i k q p true =
    if i = k ∧ p = q then 2 * t else 0
  minus (i k : Fin n) (p q : Fin 8) :
    weight T i k p q false + weight T i k q p false = 0

/-- Periodic cross-correlation at shift `d`. -/
def corr {G : Type} [Add G] [Fintype G] (a b : G → ℤ) (d : G) : ℤ :=
  ∑ x : G, a x * b (x + d)

end TwoPair
