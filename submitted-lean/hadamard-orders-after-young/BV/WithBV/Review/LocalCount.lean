/- Source: claude-young-review, Review/LocalCount.lean. -/
import Mathlib

/-!
# The local count `K_p(n)` of almost.tex Section 5

`K_p(n)` counts pairs `(L, q)` modulo `p` with
`q, 2L-1, n-qL-1, 2L-2n+2qL-1` all nonzero.  The draft claims, for `p >= 5`,
`K_p(n) >= (p-2)(p-3) + (p-1) 1[p does not divide (n-1)(2n+1)]`.
-/

open Finset

namespace Review.LocalCount

variable {p : ℕ} [hp : Fact p.Prime]

abbrev good (n L q : ZMod p) : Prop :=
  q ≠ 0 ∧ 2*L-1 ≠ 0 ∧ n-q*L-1 ≠ 0 ∧ 2*L-2*n+2*q*L-1 ≠ 0

noncomputable def K (n : ZMod p) : ℕ := by
  classical exact (univ.filter fun x : ZMod p × ZMod p => good n x.1 x.2).card

/-- For `L` other than `0` and `1/2`, at most three values of `q` fail. -/
theorem row_generic (n L : ZMod p) (two : (2 : ZMod p) ≠ 0) (h0 : L ≠ 0) (h2 : 2*L-1 ≠ 0) :
    p - 3 ≤ (univ.filter fun q => good n L q).card := by
  classical
  let bad : Finset (ZMod p) := {0, (n-1)*L⁻¹, (2*n+1-2*L)*(2*L)⁻¹}
  have sub : univ \ bad ⊆ univ.filter fun q => good n L q := by
    intro q hq
    simp only [bad, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hq
    obtain ⟨hq0, hq1, hq2⟩ := hq
    refine mem_filter.mpr ⟨mem_univ _, hq0, h2, ?_, ?_⟩
    · intro h; apply hq1
      rw [eq_mul_inv_iff_mul_eq₀ h0]; linear_combination -h
    · have h2L : 2 * L ≠ 0 := mul_ne_zero two h0
      intro h; apply hq2
      rw [eq_mul_inv_iff_mul_eq₀ h2L]; linear_combination h
  have := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card] at this
  have hb : bad.card ≤ 3 := by
    simp only [bad]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))
  omega

/-- For `L = 0` all nonzero `q` are allowed when `(n-1)(2n+1) != 0`. -/
theorem row_zero (n : ZMod p) (h : (n-1)*(2*n+1) ≠ 0) :
    p - 1 ≤ (univ.filter fun q => good n 0 q).card := by
  classical
  have h1 : n - 1 ≠ 0 := left_ne_zero_of_mul h
  have h2 : 2*n+1 ≠ 0 := right_ne_zero_of_mul h
  have sub : univ.erase 0 ⊆ univ.filter fun q => good n (0 : ZMod p) q := by
    intro q hq
    refine mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hq).1, by simp, by simpa using h1, ?_⟩
    intro h'; apply h2; linear_combination -h'
  have := card_le_card sub
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
  exact this

theorem K_eq (n : ZMod p) :
    K n = ∑ L : ZMod p, (univ.filter fun q => good n L q).card := by
  classical
  unfold K
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun L _ => ?_
  rw [card_filter]

/-- The lower bound for `K_p(n)` claimed in almost.tex Section 5. -/
theorem K_lower (n : ZMod p) (h5 : 5 ≤ p) :
    (p - 2) * (p - 3) + (if (n-1)*(2*n+1) ≠ 0 then p - 1 else 0) ≤ K n := by
  classical
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  let S : Finset (ZMod p) := (univ.erase 0).erase (2⁻¹)
  have half_ne : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero two
  have hS : S.card = p - 2 := by
    simp only [S]
    rw [card_erase_of_mem (mem_erase.mpr ⟨half_ne, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  have gen : ∀ L ∈ S, p - 3 ≤ (univ.filter fun q => good n L q).card := by
    intro L hL
    obtain ⟨hL2, hL0⟩ := mem_erase.mp hL
    refine row_generic n L two (mem_erase.mp hL0).1 ?_
    intro h; apply hL2
    have : (2 : ZMod p) * L = 1 := by linear_combination h
    exact (inv_eq_of_mul_eq_one_right this).symm
  have zS : (0 : ZMod p) ∉ S := by simp [S]
  rw [K_eq]
  have split : ∑ L : ZMod p, (univ.filter fun q => good n L q).card ≥
      ∑ L ∈ insert 0 S, (univ.filter fun q => good n L q).card :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert zS] at split
  have gsum : (p - 2) * (p - 3) ≤ ∑ L ∈ S, (univ.filter fun q => good n L q).card := by
    rw [← hS, ← smul_eq_mul, ← sum_const]; exact sum_le_sum gen
  split_ifs with h
  · have := row_zero n h; omega
  · omega

end Review.LocalCount
