module

public import TwoPair.Gram
public import TwoPair.Sequences

/-!
# Periodic quadruples

The row identity below also applies to inputs with nonzero off-peak correlations.
-/

@[expose] public section

namespace TwoPair

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Four sign words, without correlation or mask assumptions. -/
def Signs (f : Fin 4 → G → ℤ) : Prop := ∀ i x, f i x = 1 ∨ f i x = -1

/-- Sum of the four periodic autocorrelations, also for ternary words. -/
def total (f : Fin 4 → G → ℤ) (d : G) : ℤ := ∑ i, corr (f i) (f i) d

/-- Unrestricted complementary sign quadruples. -/
structure Complementary (f : Fin 4 → G → ℤ) : Prop where
  sign : Signs f
  zero (d : G) : d ≠ 0 → total f d = 0

theorem Hyp.complementary {h : G} {f : Fin 4 → G → ℤ} (hf : Hyp h f) :
    Complementary f := ⟨hf.sign, hf.zero⟩

theorem Signs.total_zero {f : Fin 4 → G → ℤ} (hs : Signs f) :
    total f 0 = 4 * (Fintype.card G : ℤ) := by
  have sq (i : Fin 4) (x : G) : f i x * f i x = 1 := by
    rcases hs i x with e | e <;> rw [e] <;> decide
  simp [total, corr, sq]

/-- Unconditional row identity before the correlations have been specified. -/
theorem sign_row_inner {n : ℕ} {T : Table n} {t : ℤ} {f : Fin 4 → G → ℤ}
    (ht : Certified T t) (hs : Signs f) (h : G) (i k : Fin n) (x z : G) :
    (∑ jy, assemble T (channel h f) (i,x) jy * assemble T (channel h f) (k,z) jy) =
      if i = k then t * total f (x - z) else 0 := by
  have hu : Parity h (channel h f) := channel_neg h f
  rw [row_inner ht hu, channel_total hs h]
  rfl

end TwoPair
