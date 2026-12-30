import Young.SieveFactor
import Young.SieveTruncate

open Finset
namespace Young.Sieve

noncomputable def denominator (P : Finset ℕ) (j K : ℕ) (L : ℝ) : ℝ :=
  ∑ S ∈ (P.filter (fun p => ¬p ∣ K)).powerset with
    (∑ p ∈ (S : Finset ℕ), Real.log p) ≤ L, W j S

theorem denominator_bound {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime)
    (large : ∀ p ∈ P, 5 ≤ p) {j K : ℕ} (kp : 0 < K) (lo : 1 ≤ j) (hi : j ≤ 2)
    {L : ℝ} (lp : 0 < L) (avg : ∑ p ∈ P, (j:ℝ)*Real.log p/p ≤ L/2) :
    (∏ p ∈ P, ((p:ℝ)/((p:ℝ)-1))^j) ≤ 2*G K * denominator P j K L := by
  let T := P.filter (fun p => ¬p ∣ K)
  have sub : T ⊆ P := filter_subset _ _
  have mean : ∑ p ∈ T, (j:ℝ)*Real.log p/p ≤ L/2 :=
    (sum_le_sum_of_subset_of_nonneg sub fun p _ _ =>
      div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg p)) (by positivity)).trans avg
  have half := half_prod_le_sum_W (fun p hp => by have := large p (sub hp); omega) lo hi lp mean
  apply (prod_factor_le_G P pr large kp lo hi).trans
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp half |>.trans_eq
    (mul_comm _ 2)) (G_nonneg K)

end Young.Sieve
