module

public import TwoPair.Converse
public import TwoPair.Example
public import TwoPair.Interpolation
public import TwoPair.FourthPowers
public import TwoPair.Separation
public import TwoPair.Recovery
public import TwoPair.Resistant
public import TwoPair.BorderExample

/-!
# Two pairs of reversal masks for Hadamard orders 20m and 28m

We use the coupled Plotkin arrays in Austin Schumer, *Hadamard matrices of order 6852*,
§9, https://hexagonmath.org/2612.04079v2. Relabelling their even and odd variables
independently means mask agreement is needed only within each of two pairs.
-/

@[expose] public section

namespace TwoPair

/-- A complementary quadruple on a finite abelian group, with equal reversal masks
within each pair for one reflection, yields Hadamard matrices of **both** orders. -/
theorem two_pair {G : Type} [AddCommGroup G] [Fintype G]
    {h : G} {f : Fin 4 → G → ℤ} (hf : Hyp h f) :
    HasHadamard (20 * Fintype.card G) ∧ HasHadamard (28 * Fintype.card G) :=
  ⟨certified_order cert5 (by decide) hf, certified_order cert7 (by decide) hf⟩

/-- The cyclic version, with no parity restriction on the length or the reflection. -/
theorem cyclic {m : ℕ} [NeZero m] {h : ZMod m} {f : Fin 4 → ZMod m → ℤ}
    (hf : Hyp h f) : HasHadamard (20 * m) ∧ HasHadamard (28 * m) := by
  simpa only [ZMod.card] using two_pair hf

/-- For these particular assignments of the labels, either constructed matrix is
Hadamard exactly when the pairwise masks and autocorrelations satisfy `Hyp`. -/
theorem two_pair_iff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G) {f : Fin 4 → G → ℤ} (hs : ∀ i x, f i x = 1 ∨ f i x = -1) :
    ((assemble table5 (channel h f)).IsHadamard ↔ Hyp h f) ∧
    ((assemble table7 (channel h f)).IsHadamard ↔ Hyp h f) :=
  ⟨certified_iff cert5 (by decide) covers5 hs, certified_iff cert7 (by decide) covers7 hs⟩

end TwoPair
