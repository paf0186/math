module

public import TwoPair.Gram
public import TwoPair.Sequences

/-!
# A certified cell table constructs a Hadamard matrix
-/

@[expose] public section

namespace TwoPair

/-- A real sign Hadamard matrix of order `N`, with exact integer arithmetic. -/
def HasHadamard (N : ℕ) : Prop := ∃ M : Matrix (Fin N) (Fin N) ℤ, M.IsHadamard

variable {G : Type} [AddCommGroup G] [Fintype G] {f : Fin 4 → G → ℤ} {h : G}
variable {n : ℕ} [NeZero n] {t : ℤ} {T : Table n}

/-- The explicit matrix has unit entries and orthogonal rows and columns. -/
theorem certified_hadamard [DecidableEq G] (ht : Certified T t) (hn : (n : ℤ) = 4 * t)
    (hf : Hyp h f) : (assemble T (channel h f)).IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
  · intro ix jy
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    exact cell_sign hf (T ix.1 jy.1) (ht.valid _ _) _
  · ext ⟨i,x⟩ ⟨k,z⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hn]
    have hu : Parity h (channel h f) := channel_neg h f
    rw [row_inner ht hu, channel_sum hf]
    by_cases hik : i = k <;> by_cases hxz : x = z <;>
      simp [hik, hxz, sub_eq_zero]
    ring
  · rw [isRegular_iff_ne_zero]
    exact_mod_cast Fintype.card_ne_zero

/-- Reindex the block construction by the usual `Fin` of the claimed order. -/
theorem certified_order (ht : Certified T t) (hn : (n : ℤ) = 4 * t)
    (hf : Hyp h f) : HasHadamard (n * Fintype.card G) := by
  classical
  let e : (Fin n × G) ≃ Fin (n * Fintype.card G) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨_, (certified_hadamard ht hn hf).reindex e e⟩

end TwoPair
