/- Source: claude-six-products, Young/Three/Count.lean. -/
import Mathlib

/-!
# three.tex (6): counting divisors of a product of primes

A divisor of `∏ z_i` with every `z_i` prime is a subproduct.  Subsets of
`Fin m` with at most `J` elements number at most `(m+1)^J`.
-/

open Finset

namespace Young.Three

theorem dvd_prod_primes {ι : Type*} [DecidableEq ι] (z : ι → ℕ) (hz : ∀ i, (z i).Prime)
    (s : Finset ι) : ∀ g : ℕ, g ∣ ∏ i ∈ s, z i → ∃ S ⊆ s, g = ∏ i ∈ S, z i := by
  induction s using Finset.induction_on with
  | empty => intro g hg; exact ⟨∅, subset_refl _, by simpa using hg⟩
  | insert a s ha ih =>
    intro g hg
    rw [prod_insert ha] at hg
    by_cases hd : z a ∣ g
    · obtain ⟨g', rfl⟩ := hd
      have : g' ∣ ∏ i ∈ s, z i := (Nat.mul_dvd_mul_iff_left (hz a).pos).mp hg
      obtain ⟨S, hS, rfl⟩ := ih g' this
      refine ⟨insert a S, insert_subset_insert a hS, ?_⟩
      rw [prod_insert (fun h => ha (hS h))]
    · have hc : Nat.Coprime g (z a) := ((Nat.Prime.coprime_iff_not_dvd (hz a)).2 hd).symm
      have : g ∣ ∏ i ∈ s, z i := by
        exact hc.dvd_of_dvd_mul_left hg
      obtain ⟨S, hS, rfl⟩ := ih g this
      exact ⟨S, hS.trans (subset_insert a s), rfl⟩

/-- Subsets of `Fin m` with at most `J` elements. -/
def small (m J : ℕ) : Finset (Finset (Fin m)) := univ.filter fun S => S.card ≤ J

theorem card_small (m J : ℕ) : (small m J).card ≤ (m + 1) ^ J := by
  have hsub : small m J ⊆ (range (J + 1)).biUnion fun j => powersetCard j univ := by
    intro S hS
    simp only [small, mem_filter, mem_univ, true_and] at hS
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨S.card, by omega, subset_univ _, rfl⟩
  calc (small m J).card ≤ ((range (J + 1)).biUnion fun j => powersetCard j univ).card :=
        card_le_card hsub
    _ ≤ ∑ j ∈ range (J + 1), (powersetCard j (univ : Finset (Fin m))).card := card_biUnion_le
    _ = ∑ j ∈ range (J + 1), m.choose j := by simp [card_powersetCard]
    _ ≤ ∑ j ∈ range (J + 1), m ^ j * 1 ^ (J - j) * J.choose j := by
        refine sum_le_sum fun j hj => ?_
        have h1 : 1 ≤ J.choose j := Nat.choose_pos (by rw [mem_range] at hj; omega)
        calc m.choose j ≤ m ^ j := Nat.choose_le_pow m j
          _ ≤ m ^ j * 1 ^ (J - j) * J.choose j := by
              rw [one_pow, mul_one]; exact Nat.le_mul_of_pos_right _ h1
    _ = (m + 1) ^ J := (add_pow m 1 J).symm

/-- Distinct primes above `P` dividing `n`: at most `J` of them if `n < P^(J+1)`. -/
theorem card_le_of_prod_lt {ι : Type*} (s : Finset ι) (z : ι → ℕ) {P J n : ℕ}
    (hz : ∀ i ∈ s, P < z i) (hn : ∏ i ∈ s, z i ≤ n) (hnP : n < P ^ (J + 1)) : s.card ≤ J := by
  by_contra h
  rw [not_le] at h
  have : P ^ (J + 1) ≤ ∏ i ∈ s, z i :=
    calc P ^ (J + 1) ≤ P ^ s.card := by
          rcases Nat.eq_zero_or_pos P with hP | hP
          · subst hP
            rw [zero_pow (by omega)]; exact Nat.zero_le _
          · exact Nat.pow_le_pow_right hP h
      _ = ∏ _i ∈ s, P := by rw [prod_const]
      _ ≤ ∏ i ∈ s, z i := prod_le_prod' fun i hi => (hz i hi).le
  omega

end Young.Three
