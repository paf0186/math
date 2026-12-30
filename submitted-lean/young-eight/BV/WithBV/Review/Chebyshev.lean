/- Source: claude-young-review, Review/Chebyshev.lean. -/
import Mathlib

/-!
# From the replacement and model estimates to the exceptional set

almost.tex Section 1 says the two limits (replace) and (model) imply
Theorem 1 "by Chebyshev's inequality".  The limits are nested
(`epsilon -> 0`, then `z -> infinity`, then `X -> infinity`), so the order
of choices matters.  This file checks the finite Chebyshev step and the
order of the limits.

The same finite step, with explicit rates, is the last line of the
quantitative appendix of primes.tex and of the first moment in
four-density.tex.
-/

open Finset Filter

namespace Review.Chebyshev

/-- Finite Chebyshev step.  On a finite set `N` of targets, if
`sum (F - G)^2 <= eta` and at most `theta` targets have `G < eps*M`, then at
most `theta + eta / (eps*M)^2` targets have `F <= 0`. -/
theorem finite_step (N : Finset ℕ) (F G : ℕ → ℝ) (eps M eta theta : ℝ) (hM : 0 < eps * M)
    (hrep : ∑ n ∈ N, (F n - G n) ^ 2 ≤ eta)
    (hmod : ((N.filter fun n => G n < eps * M).card : ℝ) ≤ theta) :
    ((N.filter fun n => F n ≤ 0).card : ℝ) ≤ theta + eta / (eps * M) ^ 2 := by
  classical
  set A := N.filter fun n => F n ≤ 0
  set B := N.filter fun n => G n < eps * M
  set C := N.filter fun n => eps * M ≤ (F n - G n) ^ 2 / (eps * M)
  have sub : A ⊆ B ∪ C := by
    intro n hn
    obtain ⟨hnN, hF⟩ := mem_filter.mp hn
    by_cases hG : G n < eps * M
    · exact mem_union_left _ (mem_filter.mpr ⟨hnN, hG⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hnN, ?_⟩)
      replace hG := not_lt.mp hG
      rw [le_div_iff₀ hM]
      nlinarith
  have hC : (C.card : ℝ) * (eps * M) ^ 2 ≤ eta := by
    calc (C.card : ℝ) * (eps * M) ^ 2 = ∑ _n ∈ C, (eps * M) ^ 2 := by simp
      _ ≤ ∑ n ∈ C, (F n - G n) ^ 2 := by
          apply sum_le_sum
          intro n hn
          have := (mem_filter.mp hn).2
          rw [le_div_iff₀ hM] at this
          nlinarith
      _ ≤ ∑ n ∈ N, (F n - G n) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ eta := hrep
  have hC' : (C.card : ℝ) ≤ eta / (eps * M) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact hC
  have := card_le_card sub
  have := (card_union_le B C)
  have : (A.card : ℝ) ≤ B.card + C.card := by exact_mod_cast (card_le_card sub).trans this
  linarith

/-- The order of limits in almost.tex.  Normalized quantities, for
`eps > 0`, model cutoff `z` and scale `X`:
* `E z X`: the normalized mean square in (replace);
* `Bad eps z X`: the proportion with `F_{B_z} < eps M` in (model);
* `Exc X`: the proportion with `F_B <= 0`.
Chebyshev gives `Exc X <= Bad eps z X + E z X / eps^2`.  The hypotheses
are the two displayed limits, written as `eventually` statements. -/
theorem limits (E : ℕ → ℕ → ℝ) (Bad : ℝ → ℕ → ℕ → ℝ) (Exc : ℕ → ℝ)
    (cheb : ∀ eps > 0, ∀ z X, Exc X ≤ Bad eps z X + E z X / eps ^ 2)
    (replace : ∀ η > 0, ∀ᶠ z in atTop, ∀ᶠ X in atTop, E z X ≤ η)
    (model : ∀ η > 0, ∃ eps > 0, ∀ᶠ z in atTop, ∀ᶠ X in atTop, Bad eps z X ≤ η) :
    ∀ η > 0, ∀ᶠ X in atTop, Exc X ≤ η := by
  intro η hη
  obtain ⟨eps, heps, hm⟩ := model (η / 2) (by positivity)
  have hr := replace (η / 2 * eps ^ 2) (by positivity)
  obtain ⟨z, hz⟩ := (hm.and hr).exists
  filter_upwards [hz.1, hz.2] with X h1 h2
  have := cheb eps heps z X
  have : E z X / eps ^ 2 ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

end Review.Chebyshev
