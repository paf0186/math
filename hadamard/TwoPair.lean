module

public import TwoPair.Converse
public import TwoPair.Example
public import TwoPair.ConstantProduct
public import TwoPair.Census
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

/-- The very same input with no alignable triple works in both coupled arrays. -/
theorem separated_arrays {m : ℕ} (h : Sparse.SeparatedInput m) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (f : Fin 4 → G → ℤ),
      Fintype.card G = m ∧ Hyp 0 f ∧ Separated f ∧
      (assemble table5 (channel 0 f)).IsHadamard ∧
      (assemble table7 (channel 0 f)).IsHadamard := by
  classical
  obtain ⟨G,_,_,f,hm,hf,hs⟩ := h
  have e := two_pair_iff (0:G) hf.sign
  exact ⟨G,_,_,inferInstance,f,hm,hf,hs,e.1.mpr hf,e.2.mpr hf⟩

theorem separated_orders {m : ℕ} (h : Sparse.SeparatedInput m) :
    HasHadamard (4*m) ∧ HasHadamard (20*m) ∧ HasHadamard (28*m) ∧
      ∀ l : ℕ, HasHadamard (4*(m*(2^l+1))) := by
  have hp := h.finish
  obtain ⟨_,_,_,_,rfl,hf,_⟩ := h
  exact ⟨goethals_seidel hf.complementary,(two_pair hf).1,(two_pair hf).2,hp⟩

/-- Unconditional existence, including the inputs. No primality or search
hypothesis is imposed on the odd parameter. -/
theorem infinite_family {a : ℕ} (ha : Odd a) (j k : ℕ) :
    let m := (2^(k+1)+1) * (a^4*(9^j*25))
    Sparse.SeparatedInput m ∧ HasHadamard (4*m) ∧ HasHadamard (20*m) ∧
      HasHadamard (28*m) ∧ ∀ l : ℕ, HasHadamard (4*(m*(2^l+1))) := by
  have h := Sparse.resistant_with_power ha j k
  exact ⟨h,separated_orders h⟩

end TwoPair
