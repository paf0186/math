/- Source: claude-young-review, Review/Lemma1/Sparse.lean. -/
import WithBV.Review.Lemma1.Steps

/-!
# The sparse comparison sums

Functions bounded by `Lambda(n) - lambda(n)` on `(0, x]` and vanishing
elsewhere have `sum_{n < P} |g(n)| <= psi(x) - theta(x) <= 2 sqrt x log x`.
-/

open Finset Real

namespace Review.Lemma1

open Review.Almost ArithmeticFunction

theorem vM_sub_lam_nonneg (n : ℕ) : 0 ≤ vonMangoldt n - lam n := by
  unfold lam
  split_ifs with h
  · rw [vonMangoldt_apply_prime h]; simp
  · simp [vonMangoldt_nonneg]

theorem vM_sub_lam_eq (n : ℕ) :
    vonMangoldt n - lam n = if n.Prime then 0 else vonMangoldt n := by
  unfold lam; split_ifs with h
  · rw [vonMangoldt_apply_prime h]; ring
  · ring

theorem sparse_sum (P : ℕ) (x : ℝ) (hx : 1 ≤ x) (g : ℤ → ℂ)
    (hg : ∀ n : ℕ, ‖g n‖ ≤ if 0 < n ∧ (n : ℝ) ≤ x then vonMangoldt n - lam n else 0) :
    ∑ n ∈ range P, ‖g n‖ ≤ 2 * √x * Real.log x := by
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le hx)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  calc ∑ n ∈ range P, ‖g n‖
      ≤ ∑ n ∈ range P, (if 0 < n ∧ (n : ℝ) ≤ x then vonMangoldt n - lam n else 0) :=
        sum_le_sum fun n _ => hg n
    _ = ∑ n ∈ (range P).filter (fun n : ℕ => 0 < n ∧ (n : ℝ) ≤ x), (vonMangoldt n - lam n) := by
        rw [sum_filter]
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (vonMangoldt n - lam n) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨-, h1, h2⟩ := mem_filter.mp hn
          exact mem_Ioc.mpr ⟨h1, Nat.le_floor h2⟩
        · intro n _ _; exact vM_sub_lam_nonneg n
    _ = ∑ n ∈ Ioc 0 ⌊x⌋₊ with ¬n.Prime, vonMangoldt n := by
        rw [sum_filter]
        exact sum_congr rfl fun n _ => by rw [vM_sub_lam_eq]; split_ifs <;> simp

end Review.Lemma1
