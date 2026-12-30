import ButsonTowers.ScalarFrame
import Mathlib.Tactic

/-! Binary characters for identification and the common centre of the trade family. -/
open Finset Matrix
open scoped BigOperators

namespace Identification

abbrev Bits (a : ℕ) := Fin a → ZMod 2
abbrev Labels (a b : ℕ) := Bits a × Bits b

variable {a b : ℕ}

theorem card_bits (a : ℕ) : Fintype.card (Bits a) = 2 ^ a := by
  simp [Bits, ZMod.card]

theorem card_labels (a b : ℕ) : Fintype.card (Labels a b) = 2 ^ (a+b) := by
  rw [Fintype.card_prod, card_bits, card_bits, pow_add]

def bitSign (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

theorem bitSign_add (x y : ZMod 2) : bitSign (x+y) = bitSign x * bitSign y := by
  have cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have two : (1: ZMod 2) + 1 = 0 := by decide
  rcases cases x with rfl | rfl <;> rcases cases y with rfl | rfl <;> simp [bitSign, two]

def walsh (a b : ℕ) : Matrix (Labels a b) (Labels a b) ℚ :=
  fun u v => bitSign (u.1 ⬝ᵥ v.1 + u.2 ⬝ᵥ v.2)

theorem walsh_sign (u v : Labels a b) :
    walsh a b u v = 1 ∨ walsh a b u v = -1 := by
  unfold walsh bitSign
  split <;> simp

theorem walsh_symmetric (a b : ℕ) : (walsh a b).transpose = walsh a b := by
  ext u v
  simp only [transpose_apply, walsh]
  rw [dotProduct_comm v.1, dotProduct_comm v.2]

theorem walsh_add (u v j : Labels a b) :
    walsh a b (u + v) j = walsh a b u j * walsh a b v j := by
  simp only [walsh, Prod.fst_add, Prod.snd_add, add_dotProduct]
  rw [← bitSign_add]
  congr 1
  abel

theorem walsh_triple (u v w j : Labels a b) :
    walsh a b u j * walsh a b v j * walsh a b w j = walsh a b (u + v + w) j := by
  rw [walsh_add, walsh_add]

private theorem translation_cancel {X : Type*} [Fintype X] [AddGroup X]
    (f : X → ℚ) (w : X) (he : ∀ z, f (z + w) = -f z) : ∑ z, f z = 0 := by
  have ht := Equiv.sum_comp (Equiv.addRight w) f
  change (∑ z, f (z + w)) = ∑ z, f z at ht
  simp only [he, sum_neg_distrib] at ht
  exact CharZero.neg_eq_self_iff.mp ht

theorem char_dot (x y : Bits a) :
    (∑ z : Bits a, bitSign (x ⬝ᵥ z) * bitSign (y ⬝ᵥ z)) =
      if x = y then (Fintype.card (Bits a) : ℚ) else 0 := by
  by_cases h : x = y
  · subst y
    have hs (z : Bits a) : bitSign (x ⬝ᵥ z) * bitSign (x ⬝ᵥ z) = 1 := by
      unfold bitSign
      split <;> norm_num
    simp [hs]
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  let f (z : Bits a) := bitSign (x ⬝ᵥ z) * bitSign (y ⬝ᵥ z)
  have hn : bitSign (x i) * bitSign (y i) = -1 := by
    have aux : ∀ p q : ZMod 2, p ≠ q → p + q ≠ 0 := by decide
    rw [← bitSign_add, bitSign, ite_eq_right (aux _ _ hi)]
  have he (z : Bits a) : f (z + Pi.single i 1) = -f z := by
    simp only [f, dotProduct_add, dotProduct_single_one, bitSign_add]
    rw [mul_mul_mul_comm, hn, mul_neg_one]
  exact translation_cancel f (Pi.single i 1) he

/-- When flip is true, negate precisely the rectangle y = 0, z = 0. -/
def blockWalsh (a b : ℕ) (flip : Bool) : Matrix (Labels a b) (Labels a b) ℚ :=
  fun u v => (if flip = true ∧ u.2 = 0 ∧ v.1 = 0 then -1 else 1) * walsh a b u v

theorem blockWalsh_hadamard (a b : ℕ) (flip : Bool) :
    ButsonTowers.IsHadamard (blockWalsh a b flip) := by
  refine ⟨Fintype.card_pos, ?_, ?_⟩
  · intro i j
    unfold blockWalsh
    rcases walsh_sign i j with e | e <;> rw [e] <;> split <;> norm_num
  ext ⟨x,y⟩ ⟨x',y'⟩
  let s (u : Bits b) (z : Bits a) : ℚ :=
    if flip = true ∧ u = 0 ∧ z = 0 then -1 else 1
  let g (z : Bits a) := s y z * s y' z * (bitSign (x ⬝ᵥ z) * bitSign (x' ⬝ᵥ z))
  have he (z : Bits a) (t : Bits b) :
      blockWalsh a b flip (x,y) (z,t) * blockWalsh a b flip (x',y') (z,t) =
        g z * (bitSign (y ⬝ᵥ t) * bitSign (y' ⬝ᵥ t)) := by
    simp only [blockWalsh, walsh, bitSign_add, g, s]
    ring
  simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Fintype.sum_prod_type, he, ← mul_sum, char_dot]
  by_cases h : y = y'
  · subst y'
    have hs (z : Bits a) : s y z * s y z = 1 := by
      unfold s
      split <;> norm_num
    simp only [g, hs, one_mul, ← sum_mul, char_dot, Fintype.card_prod, Nat.cast_mul,
      Prod.mk.injEq, and_true, ite_true]
    split <;> simp
  · simp [h]

theorem walsh_hadamard (a b : ℕ) : ButsonTowers.IsHadamard (walsh a b) := by
  have he : blockWalsh a b false = walsh a b := by ext; simp [blockWalsh]
  rw [← he]
  exact blockWalsh_hadamard a b false

end Identification
