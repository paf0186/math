import Mathlib

/-!
# Truncating a weighted powerset sum

For `W S = ∏ p ∈ S, w p`, the sum of `W` over all subsets of `P` is
`∏ p ∈ P, (1 + w p)`. If the mean of `∑ p ∈ S, log p` under the weights `W` is at most `L / 2`,
the subsets with `∑ p ∈ S, log p ≤ L` carry at least half of that sum.
-/

namespace Young.Sieve

open Finset

section General

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- The total weight of the subsets of `P`. -/
theorem sum_powerset_prod (P : Finset ι) (w : ι → ℝ) :
    ∑ S ∈ P.powerset, ∏ p ∈ S, w p = ∏ p ∈ P, (1 + w p) :=
  (prod_one_add P).symm

/-- The total weight of the subsets of `P` that contain `q`. -/
theorem sum_powerset_filter_mem (P : Finset ι) (w : ι → ℝ) {q : ι} (hq : q ∈ P) :
    ∑ S ∈ P.powerset with q ∈ S, ∏ p ∈ S, w p = w q * ∏ p ∈ P.erase q, (1 + w p) := by
  have hmem : ∀ S ∈ (P.erase q).powerset, q ∉ S := fun S hS h =>
    notMem_erase q P (mem_powerset.mp hS h)
  rw [sum_filter]
  conv_lhs => rw [← insert_erase hq]
  rw [sum_powerset_insert (notMem_erase q P), sum_eq_zero fun S hS => if_neg (hmem S hS),
    zero_add, ← sum_powerset_prod, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [if_pos (mem_insert_self q S), prod_insert (hmem S hS)]

/-- The first moment of the additive function `S ↦ ∑ p ∈ S, a p` under the weights. -/
theorem sum_powerset_prod_mul_sum (P : Finset ι) (w a : ι → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∑ S ∈ P.powerset, (∏ p ∈ S, w p) * ∑ p ∈ S, a p =
      (∏ p ∈ P, (1 + w p)) * ∑ p ∈ P, a p * (w p / (1 + w p)) := by
  have hswap : ∑ S ∈ P.powerset, (∏ p ∈ S, w p) * ∑ q ∈ S, a q =
      ∑ q ∈ P, a q * ∑ S ∈ P.powerset with q ∈ S, ∏ p ∈ S, w p := by
    simp_rw [mul_sum]
    rw [sum_comm' (t' := P) (s' := fun q => P.powerset.filter (q ∈ ·))]
    · exact sum_congr rfl fun q _ => sum_congr rfl fun S _ => mul_comm _ _
    · intro S q
      simp only [mem_powerset, mem_filter]
      exact ⟨fun h => ⟨h, h.1 h.2⟩, fun h => h.1⟩
  rw [hswap, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hne : 1 + w q ≠ 0 := by linarith [hw q hq]
  rw [sum_powerset_filter_mem P w hq, ← mul_prod_erase P (fun p => 1 + w p) hq]
  field_simp

/-- Markov's inequality for a weighted finite sum: if the mean of `f` is at most `L / 2`, the
part with `f ≤ L` has at least half of the weight. -/
theorem half_sum_le_sum_filter_le {α : Type*} (s : Finset α) (W f : α → ℝ) {L : ℝ} (hL : 0 < L)
    (hW : ∀ x ∈ s, 0 ≤ W x) (hf : ∀ x ∈ s, 0 ≤ f x)
    (hmean : ∑ x ∈ s, W x * f x ≤ (∑ x ∈ s, W x) * (L / 2)) :
    (∑ x ∈ s, W x) / 2 ≤ ∑ x ∈ s with f x ≤ L, W x := by
  have htail : (∑ x ∈ s with ¬ f x ≤ L, W x) * L ≤ ∑ x ∈ s, W x * f x := by
    rw [sum_mul]
    calc ∑ x ∈ s with ¬ f x ≤ L, W x * L
        ≤ ∑ x ∈ s with ¬ f x ≤ L, W x * f x := by
          refine sum_le_sum fun x hx => ?_
          rw [mem_filter, not_le] at hx
          exact mul_le_mul_of_nonneg_left hx.2.le (hW x hx.1)
      _ ≤ ∑ x ∈ s, W x * f x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun x hx _ => mul_nonneg (hW x hx) (hf x hx)
  have hsplit := sum_filter_add_sum_filter_not s (fun x => f x ≤ L) W
  have hhalf : ∑ x ∈ s with ¬ f x ≤ L, W x ≤ (∑ x ∈ s, W x) / 2 := by
    refine le_of_mul_le_mul_right ?_ hL
    linarith
  linarith

/-- Truncation for general nonnegative weights `w` and sizes `a`. -/
theorem half_prod_le_sum_powerset_filter (P : Finset ι) (w a : ι → ℝ) {L : ℝ} (hL : 0 < L)
    (hw : ∀ p ∈ P, 0 ≤ w p) (ha : ∀ p ∈ P, 0 ≤ a p)
    (hmean : ∑ p ∈ P, a p * (w p / (1 + w p)) ≤ L / 2) :
    (∏ p ∈ P, (1 + w p)) / 2 ≤
      ∑ S ∈ P.powerset with ∑ p ∈ S, a p ≤ L, ∏ p ∈ S, w p := by
  rw [← sum_powerset_prod]
  refine half_sum_le_sum_filter_le P.powerset (fun S => ∏ p ∈ S, w p) (fun S => ∑ p ∈ S, a p) hL
    (fun S hS => prod_nonneg fun p hp => hw p (mem_powerset.mp hS hp))
    (fun S hS => sum_nonneg fun p hp => ha p (mem_powerset.mp hS hp)) ?_
  rw [sum_powerset_prod_mul_sum P w a hw, sum_powerset_prod]
  exact mul_le_mul_of_nonneg_left hmean (prod_nonneg fun p hp => by linarith [hw p hp])

end General

/-- The sieve weight `W S = ∏ p ∈ S, j / (p - j)`. -/
noncomputable def W (j : ℕ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, (j : ℝ) / ((p : ℝ) - j)

theorem weight_nonneg {j p : ℕ} (hjp : j < p) : 0 ≤ (j : ℝ) / ((p : ℝ) - j) := by
  have : (j : ℝ) < p := by exact_mod_cast hjp
  exact div_nonneg j.cast_nonneg (by linarith)

theorem W_nonneg {j : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, j < p) : 0 ≤ W j S :=
  prod_nonneg fun p hp => weight_nonneg (hS p hp)

/-- The proportion of the weight on sets containing `p` is `j / p`. -/
theorem weight_div_one_add {j p : ℕ} (hjp : j < p) :
    (j : ℝ) / ((p : ℝ) - j) / (1 + (j : ℝ) / ((p : ℝ) - j)) = j / p := by
  have h : (j : ℝ) < p := by exact_mod_cast hjp
  have hp : (p : ℝ) ≠ 0 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hd : (p : ℝ) - j ≠ 0 := by linarith
  have hone : 1 + (j : ℝ) / ((p : ℝ) - j) = p / ((p : ℝ) - j) := by
    field_simp
    ring
  rw [hone, div_div_div_cancel_right₀ hd]

/-- The subsets of `P` with `∑ p ∈ S, log p ≤ L` carry at least half of the total weight. -/
theorem half_prod_le_sum_W {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) {j : ℕ} (_hj1 : 1 ≤ j)
    (hj2 : j ≤ 2) {L : ℝ} (hL : 0 < L)
    (hmean : ∑ p ∈ P, (j : ℝ) * Real.log p / p ≤ L / 2) :
    (∏ p ∈ P, (1 + (j : ℝ) / ((p : ℝ) - j))) / 2 ≤
      ∑ S ∈ P.powerset with (∑ p ∈ (S : Finset ℕ), Real.log p) ≤ L, W j S := by
  have hlt : ∀ p ∈ P, j < p := fun p hp => by have := hP p hp; omega
  refine half_prod_le_sum_powerset_filter P (fun p : ℕ => (j : ℝ) / ((p : ℝ) - j))
    (fun p : ℕ => Real.log p) hL (fun p hp => weight_nonneg (hlt p hp))
    (fun p _ => Real.log_natCast_nonneg p) ?_
  refine le_of_eq_of_le (sum_congr rfl fun p hp => ?_) hmean
  rw [weight_div_one_add (hlt p hp)]
  ring

end Young.Sieve
