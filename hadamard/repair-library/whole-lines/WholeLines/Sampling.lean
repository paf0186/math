import WholeLines
import Mathlib.Data.Finset.Powerset

/-! Finite means for uniform sampling of a fixed number of labels. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mean over the uniformly weighted subsets of size r. -/
def subsetMean (r : ℕ) (f : Finset I → ℚ) : ℚ :=
  (∑ R ∈ (univ : Finset I).powersetCard r, f R) / (Fintype.card I).choose r

/-- The inclusion probability for v specified labels. -/
def inclusion (n r v : ℕ) : ℚ :=
  (r.descFactorial v : ℚ) / (n.descFactorial v : ℚ)

theorem inclusion_nonneg (n r v : ℕ) : 0 ≤ inclusion n r v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem subset_mean_inclusion_count (r : ℕ) (T : Finset I) :
    subsetMean r (fun R => if T ⊆ R then 1 else 0) =
      if T.card ≤ r then
        ((Fintype.card I - T.card).choose (r - T.card) : ℚ) / (Fintype.card I).choose r
      else 0 := by
  unfold subsetMean
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  split_ifs with h
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h, card_univ]
  · have he : ((univ : Finset I).powersetCard r).filter (T ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro R hR
      exact h ((card_le_card (mem_filter.mp hR).2).trans_eq
        (mem_powersetCard.mp (mem_filter.mp hR).1).2)
    simp [he]

theorem subset_mean_inclusion (r : ℕ) (hr : r ≤ Fintype.card I) (T : Finset I) :
    subsetMean r (fun R => if T ⊆ R then 1 else 0) =
      inclusion (Fintype.card I) r T.card := by
  let n := Fintype.card I
  have hv : T.card ≤ n := card_le_univ T
  rw [subset_mean_inclusion_count, inclusion]
  by_cases h : T.card ≤ r
  · rw [ite_eq_left h, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [mul_div_mul_left _ _ (by positivity : (T.card.factorial : ℚ) ≠ 0)]
    change ((n - T.card).choose (r - T.card) : ℚ) / (n.choose r : ℚ) =
      (r.choose T.card : ℚ) / (n.choose T.card : ℚ)
    have hn : (n.choose r : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
    have hv' : (n.choose T.card : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hv).ne'
    rw [div_eq_div_iff hn hv', mul_comm _ (n.choose T.card : ℚ),
      mul_comm (r.choose T.card : ℚ)]
    exact_mod_cast (Nat.choose_mul (n := n) h).symm
  · rw [ite_eq_right h, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
    simp

theorem inclusion_le_pow {n r : ℕ} (hr : r ≤ n) (v : ℕ) :
    inclusion n r v ≤ ((r : ℚ) / n)^v := by
  induction v with
  | zero => simp [inclusion]
  | succ v ih =>
    by_cases hv : v + 1 ≤ r
    · have hvr : v ≤ r := by omega
      have hvn : v + 1 ≤ n := hv.trans hr
      have hd : (0 : ℚ) < n - v := sub_pos.mpr (by exact_mod_cast (show v < n by omega))
      have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
      have hq : ((r : ℚ) - v) / ((n : ℚ) - v) ≤ (r : ℚ) / n := by
        rw [div_le_div_iff₀ hd hn]
        have hcast : (r : ℚ) ≤ n := by exact_mod_cast hr
        nlinarith [mul_nonneg (show (0 : ℚ) ≤ v by positivity) (sub_nonneg.mpr hcast)]
      rw [inclusion, Nat.descFactorial_succ, Nat.descFactorial_succ]
      push_cast [Nat.cast_sub hvr, Nat.cast_sub (hvr.trans hr)]
      rw [mul_div_mul_comm, pow_succ']
      exact mul_le_mul hq ih (inclusion_nonneg n r v) (by positivity)
    · rw [inclusion, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hv)]
      simpa using pow_nonneg (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg n) :
        0 ≤ (r : ℚ) / n) (v + 1)

/-- Requiring v additional labels costs at most the v-th power of the sample fraction. -/
theorem inclusion_extend_le {n r k v : ℕ} (hr : r ≤ n) (hn : k + v ≤ n) :
    inclusion n r (k + v) ≤ inclusion n r k * ((r : ℚ) / n)^v := by
  by_cases hk : k ≤ r
  · have he : inclusion n r (k + v) = inclusion n r k * inclusion (n - k) (r - k) v := by
      unfold inclusion
      rw [← Nat.descFactorial_mul_descFactorial (n := r) (m := k + v) (k := k) (by omega),
        ← Nat.descFactorial_mul_descFactorial (n := n) (m := k + v) (k := k) (by omega)]
      rw [Nat.add_sub_cancel_left]
      push_cast
      rw [mul_div_mul_comm, mul_comm]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (inclusion_nonneg n r k)
    refine (inclusion_le_pow (Nat.sub_le_sub_right hr k) v).trans ?_
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp
    · apply pow_le_pow_left₀ (by positivity)
      have hn' : 0 < n - k := by omega
      have hh : (0 : ℚ) < (n - k : ℕ) := by exact_mod_cast hn'
      have hn₀ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [div_le_div_iff₀ hh hn₀, Nat.cast_sub hk, Nat.cast_sub (hk.trans hr)]
      have hr' : (r : ℚ) ≤ n := by exact_mod_cast hr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) k) (sub_nonneg.mpr hr')]
  · unfold inclusion
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show r < k + v by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hk)]
    simp

omit [DecidableEq I] in
theorem subset_mean_sum_comm {J : Type*} (S : Finset J) (r : ℕ)
    (f : J → Finset I → ℚ) :
    subsetMean r (fun R => ∑ j ∈ S, f j R) = ∑ j ∈ S, subsetMean r (f j) := by
  unfold subsetMean
  rw [sum_comm, sum_div]

theorem subset_mean_weighted_inclusion (r : ℕ) (hr : r ≤ Fintype.card I)
    (T : Finset I) (c : ℚ) :
    subsetMean r (fun R => if T ⊆ R then c else 0) = inclusion (Fintype.card I) r T.card * c := by
  rw [← subset_mean_inclusion r hr T]
  unfold subsetMean
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  apply sum_congr rfl
  intro R _
  split_ifs <;> simp_all

/-- Average a signed finite sum whose terms require specified labels. -/
theorem subset_mean_sum {J : Type*} (S : Finset J) (r : ℕ)
    (hr : r ≤ Fintype.card I) (labels : J → Finset I) (weight : J → ℚ) :
    subsetMean r (fun R => ∑ j ∈ S, if labels j ⊆ R then weight j else 0) =
      ∑ j ∈ S, inclusion (Fintype.card I) r (labels j).card * weight j := by
  calc
    _ = ∑ j ∈ S, subsetMean r (fun R => if labels j ⊆ R then 1 else 0) * weight j := by
      unfold subsetMean
      rw [sum_comm, sum_div]
      apply sum_congr rfl
      intro j _
      rw [div_mul_eq_mul_div, sum_mul]
      congr 1
      apply sum_congr rfl
      intro R _
      split_ifs <;> simp
    _ = _ := by simp_rw [subset_mean_inclusion r hr]

/-- Count or average the terms in a single class of support size v. -/
theorem subset_mean_sum_fixed_size {J : Type*} (S : Finset J) (r v : ℕ)
    (hr : r ≤ Fintype.card I) (labels : J → Finset I) (weight : J → ℚ)
    (hsize : ∀ j ∈ S, (labels j).card = v) :
    subsetMean r (fun R => ∑ j ∈ S, if labels j ⊆ R then weight j else 0) =
      inclusion (Fintype.card I) r v * ∑ j ∈ S, weight j := by
  rw [subset_mean_sum S r hr, mul_sum]
  exact sum_congr rfl (fun j hj => by rw [hsize j hj])

omit [DecidableEq I] in
theorem subset_mean_nonneg (r : ℕ) (f : Finset I → ℚ) (hf : ∀ R, 0 ≤ f R) :
    0 ≤ subsetMean r f :=
  div_nonneg (sum_nonneg (fun R _ => hf R)) (Nat.cast_nonneg _)

omit [DecidableEq I] in
/-- Finite Markov bound for a strictly positive threshold. -/
theorem subset_mean_tail_le (r : ℕ) (f : Finset I → ℚ)
    (hf : ∀ R, 0 ≤ f R) {t : ℚ} (ht : 0 < t) :
    subsetMean r (fun R => if t ≤ f R then 1 else 0) ≤ subsetMean r f / t := by
  rw [le_div_iff₀ ht]
  unfold subsetMean
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro R _
  split_ifs with h
  · simpa using h
  · simpa using hf R

end WholeLines
