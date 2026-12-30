import Mathlib

namespace Young
namespace Sieve

theorem energy_bound {ι : Type} [DecidableEq ι] (T : Finset ι) (N : ℕ)
    (f : ι → ℕ → ℝ) (w : ι → ℝ) (E : ℝ) (A : Finset ℕ)
    (sub : A ⊆ Finset.range N) (ok : ∀ i ∈ T, ∀ a ∈ A, f i a = w i)
    (gram : ∀ i ∈ T, ∀ j ∈ T,
      (∑ a ∈ Finset.range N, f i a * f j a) ≤ (if i = j then (N:ℝ) * w i else 0) + E) :
    (A.card:ℝ) * (∑ i ∈ T, w i)^2 ≤ N * (∑ i ∈ T, w i) + (T.card:ℝ)^2 * E := by
  calc (A.card:ℝ) * (∑ i ∈ T, w i)^2
      = ∑ a ∈ A, (∑ i ∈ T, f i a)^2 := by
        rw [Finset.sum_congr rfl (fun a ha =>
          congrArg (· ^ 2) (Finset.sum_congr rfl (fun i hi => ok i hi a ha)))]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ Finset.range N, (∑ i ∈ T, f i a)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ i ∈ T, ∑ j ∈ T, ∑ a ∈ Finset.range N, f i a * f j a := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, ((if i = j then (N:ℝ) * w i else 0) + E) :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => gram i hi j hj))
    _ = N * (∑ i ∈ T, w i) + (T.card:ℝ)^2 * E := by
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mul_sum, sq, mul_assoc]

end Sieve
end Young
