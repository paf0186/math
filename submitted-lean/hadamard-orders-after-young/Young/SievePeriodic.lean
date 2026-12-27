import Mathlib

namespace Young.Sieve

/-- A periodic function bounded by one, with mean `w` over a period, has
partial sums at most `N * w + m`. -/
theorem periodic_sum_le {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ)
    (per : ∀ a, f (a + m) = f a) (small : ∀ a, f a ≤ 1) (w : ℝ) (hw : 0 ≤ w)
    (mean : ∑ a ∈ Finset.range m, f a = m * w) (N : ℕ) :
    ∑ a ∈ Finset.range N, f a ≤ N * w + m := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases lt_or_ge N m with h | h
    · have h1 : ∑ a ∈ Finset.range N, f a ≤ N := by
        simpa using Finset.sum_le_sum (s := Finset.range N) fun a _ => small a
      have h2 : (N : ℝ) ≤ m := by exact_mod_cast h.le
      have h3 : 0 ≤ (N : ℝ) * w := by positivity
      linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have h1 := ih k (by omega)
      have h2 : ∑ a ∈ Finset.range k, f (m + a) = ∑ a ∈ Finset.range k, f a :=
        Finset.sum_congr rfl fun a _ => by rw [add_comm, per]
      rw [Finset.sum_range_add, mean, h2]
      push_cast
      linarith

end Young.Sieve
