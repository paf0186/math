import Young.SieveWeight

/-! Euler factor comparisons for the sieve weight `G`. -/

open Finset
namespace Young.Sieve

lemma factor_le_one_add_four {p : ℕ} (hp : 5 ≤ p) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ j ≤ 1 + 4 / (p : ℝ) := by
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < p := by linarith
  interval_cases j
  · rw [pow_one, div_le_iff₀ h1, add_mul, div_mul_eq_mul_div, ← sub_nonneg]
    have : (1 : ℝ) * ((p : ℝ) - 1) + 4 * ((p : ℝ) - 1) / p - p
        = (3 * p - 4) / p := by field_simp; ring
    rw [this]; apply div_nonneg <;> linarith
  · rw [div_pow, div_le_iff₀ (by positivity), ← sub_nonneg]
    have : (1 + 4 / (p : ℝ)) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2
        = (2 * (p : ℝ) ^ 2 - 7 * p + 4) / p := by field_simp; ring
    rw [this]; apply div_nonneg _ h0.le; nlinarith

lemma factor_le_one_add {p : ℕ} (hp : 5 ≤ p) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    ((p : ℝ) / ((p : ℝ) - 1)) ^ j ≤ 1 + (j : ℝ) / ((p : ℝ) - j) := by
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  interval_cases j
  · rw [pow_one]; push_cast
    rw [div_le_iff₀ h1]; field_simp; ring_nf; rfl
  · push_cast
    rw [div_pow, div_le_iff₀ (by positivity), ← sub_nonneg]
    have : (1 + 2 / ((p : ℝ) - 2)) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2
        = p / ((p : ℝ) - 2) := by field_simp; ring
    rw [this]; positivity

theorem prod_factor_le_G (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p)
    {K : ℕ} (hK : 0 < K) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    (∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) ^ j)
      ≤ G K * ∏ p ∈ P with ¬p ∣ K, (1 + (j : ℝ) / ((p : ℝ) - j)) := by
  rw [← prod_filter_mul_prod_filter_not P (fun p => p ∣ K)]
  have hnn : ∀ p ∈ P, 0 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ j := fun p hp => by
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5 p hp
    apply pow_nonneg; apply div_nonneg <;> linarith
  refine mul_le_mul ?_ ?_ (prod_nonneg fun p hp => hnn p (mem_filter.1 hp).1) (G_nonneg K)
  · calc _ ≤ ∏ p ∈ P with p ∣ K, (1 + 4 / (p : ℝ)) :=
          prod_le_prod₀ (fun p hp => hnn p (mem_filter.1 hp).1)
            fun p hp => factor_le_one_add_four (h5 p (mem_filter.1 hp).1) hj1 hj2
      _ ≤ G K := by
          refine prod_le_prod_of_subset_of_one_le₀ (fun p hp => ?_)
            (fun p _ => zero_le_one.trans (one_le_factor p)) fun p _ _ => one_le_factor p
          obtain ⟨h1, h2⟩ := mem_filter.1 hp
          exact Nat.mem_primeFactors.2 ⟨hP p h1, h2, hK.ne'⟩
  · exact prod_le_prod₀ (fun p hp => hnn p (mem_filter.1 hp).1)
      fun p hp => factor_le_one_add (h5 p (mem_filter.1 hp).1) hj1 hj2

end Young.Sieve
