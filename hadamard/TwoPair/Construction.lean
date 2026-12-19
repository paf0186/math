module

public import TwoPair.Periodic

/-!
# A certified cell table constructs a Hadamard matrix
-/

@[expose] public section

namespace TwoPair

/-- A real sign Hadamard matrix of order `N`, with exact integer arithmetic. -/
def HasHadamard (N : ℕ) : Prop := ∃ M : Matrix (Fin N) (Fin N) ℤ, M.IsHadamard

variable {G : Type} [AddCommGroup G] [Fintype G] {f : Fin 4 → G → ℤ} {h : G}
variable {n : ℕ} [NeZero n] {t : ℤ} {T : Table n}

/-- Sign coverage depends only on the pairs of labels actually used by the table. -/
def Compatible (T : Table n) (h : G) (f : Fin 4 → G → ℤ) : Prop :=
  ∀ i j x, f (T i j).e x * f (T i j).e (h-x) = f (T i j).o x * f (T i j).o (h-x)

omit [NeZero n] in
theorem Hyp.compatible (hf : Hyp h f) (ht : Certified T t) : Compatible T h f :=
  fun i j => hf.masks _ _ (ht.valid i j).1

/-- The explicit matrix has sign entries and orthogonal rows and columns. -/
theorem compatible_hadamard [DecidableEq G] (ht : Certified T t) (hn : (n : ℤ) = 4 * t)
    (hf : Complementary f) (hc : Compatible T h f) : (assemble T (channel h f)).IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
  · intro ix jy
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    exact (cell_sign_iff_mask hf.sign h (T ix.1 jy.1) (ht.valid _ _) _).mpr (hc _ _ _)
  · ext ⟨i,x⟩ ⟨k,z⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hn]
    rw [sign_row_inner ht hf.sign h]
    by_cases hik : i = k <;> by_cases hxz : x = z
    · simp [hik, hxz, hf.sign.total_zero]
      ring
    · simp [hik, hxz, hf.zero _ (sub_ne_zero.mpr hxz)]
    · simp [hik]
    · simp [hik]
  · rw [isRegular_iff_ne_zero]
    exact_mod_cast Fintype.card_ne_zero

theorem certified_hadamard [DecidableEq G] (ht : Certified T t) (hn : (n : ℤ) = 4 * t)
    (hf : Hyp h f) : (assemble T (channel h f)).IsHadamard :=
  compatible_hadamard ht hn hf.complementary (hf.compatible ht)

/-- Reindex the block construction by the usual `Fin` of the claimed order. -/
theorem compatible_order (ht : Certified T t) (hn : (n : ℤ) = 4 * t)
    (hf : Complementary f) (h : G) (hc : Compatible T h f) :
    HasHadamard (n * Fintype.card G) := by
  classical
  let e : (Fin n × G) ≃ Fin (n * Fintype.card G) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨_, (compatible_hadamard ht hn hf hc).reindex e e⟩

theorem certified_order (ht : Certified T t) (hn : (n : ℤ) = 4 * t)
    (hf : Hyp h f) : HasHadamard (n * Fintype.card G) :=
  compatible_order ht hn hf.complementary h (hf.compatible ht)

end TwoPair
