module

public import TwoPair.TableBorder

/-!
# Collapsing a block factor

When both row and column sums in a block are constant, summing the core
identity gives the exact Gram identity of the collapsed array. We will
apply this to a product where only the first factor needs a border.
-/

@[expose] public section

namespace TwoPair.Border

open Finset
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  [Nonempty G] {M : Blocks I G} {S : Array I}

theorem Core.orth (hc : Core M S) (hh : ∀ i j y, ∑ x, M i j x y = S i j) : Orth S := by
  intro i k
  have e : (Fintype.card G : ℤ) * dot S S i k =
      ∑ x, ∑ z, ∑ j, ∑ y, M i j x y * M k j z y := by
    conv_rhs =>
      arg 2; ext x
      rw [sum_comm]
      arg 2; ext j
      rw [sum_comm]
      simp only [← mul_sum,hh,← sum_mul,hc.collapse]
    simp [dot]
  apply mul_left_cancel₀ (show (Fintype.card G : ℤ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  rw [e]
  simp only [hc.gram,sum_ite_irrel,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul]
  split <;> ring

theorem extended_of_sum [Nonempty I] (hc : Core M S)
    (hh : ∀ i j y, ∑ x, M i j x y = S i j)
    (he : Signed S ∨ ∃ U L, Signed U ∧ Orth U ∧ Signed L ∧ Orth L ∧ S = U+L) :
    HasHadamard (Fintype.card I * (Fintype.card G+1)) := by
  have hs := hc.orth hh
  rcases he with h | ⟨U,L,hu,hou,hl,hol,h⟩
  · exact extend_order hc (cap_sign h hs)
  · exact extend_order hc (cap_split hu hl hs hou hol (by rw [h]; intros; rfl))

end TwoPair.Border
