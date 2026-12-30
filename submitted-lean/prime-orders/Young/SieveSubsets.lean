import Mathlib

namespace Young

namespace Sieve

theorem subset_count (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (M : ℕ)
    (T : Finset (Finset ℕ)) (sub : ∀ S ∈ T, S ⊆ P)
    (small : ∀ S ∈ T, (∏ p ∈ S, p) ≤ M) : T.card ≤ M := by
  have key : T.card ≤ (Finset.Icc 1 M).card := by
    apply Finset.card_le_card_of_injOn (fun S => ∏ p ∈ S, p)
    · intro S hS
      have hS' : S ∈ T := hS
      exact Finset.mem_coe.2 (Finset.mem_Icc.2
        ⟨Finset.prod_pos fun p h => (hp p (sub S hS' h)).pos, small S hS'⟩)
    · intro S hS S' hS' h
      have hS1 : S ∈ T := hS
      have hS2 : S' ∈ T := hS'
      have h' : (∏ p ∈ S, p) = ∏ p ∈ S', p := h
      rw [← Nat.primeFactors_prod fun p q => hp p (sub S hS1 q), h',
        Nat.primeFactors_prod fun p q => hp p (sub S' hS2 q)]
  simpa using key

theorem product_small {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime)
    (h : ∑ p ∈ S, Real.log p ≤ 8 * Real.log n) :
    (∏ p ∈ S, p) ≤ n ^ 8 := by
  have hpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos fun p q => Nat.cast_pos.2 (hp p q).pos
  have hn' : (0 : ℝ) < (n : ℝ) ^ 8 := pow_pos (Nat.cast_pos.2 hn) 8
  have hlog : Real.log (∏ p ∈ S, (p : ℝ)) ≤ Real.log ((n : ℝ) ^ 8) := by
    rw [Real.log_prod fun p q => Nat.cast_ne_zero.2 (hp p q).ne_zero,
      Real.log_pow]
    exact_mod_cast h
  have hle := (Real.log_le_log_iff hpos hn').1 hlog
  rw [← Nat.cast_prod, ← Nat.cast_pow] at hle
  exact Nat.cast_le.1 hle

end Sieve

end Young
