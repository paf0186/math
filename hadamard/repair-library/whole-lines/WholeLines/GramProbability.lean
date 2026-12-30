import WholeLines.Isolation
import WholeLines.CycleSampling

/-! Explicit failure probabilities for the finite sample. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
private theorem mean_mono (r : ℕ) {f g : Finset I → ℚ} (h : ∀ R, f R ≤ g R) :
    subsetMean r f ≤ subsetMean r g := by
  unfold subsetMean
  exact div_le_div_of_nonneg_right (sum_le_sum (fun R _ => h R)) (Nat.cast_nonneg _)

omit [LinearOrder I] in
private theorem mean_add (r : ℕ) (f g : Finset I → ℚ) :
    subsetMean r (fun R => f R + g R) = subsetMean r f + subsetMean r g := by
  unfold subsetMean
  rw [sum_add_distrib, add_div]

omit [LinearOrder I] in
private theorem mean_strict_tail (r : ℕ) (f : Finset I → ℚ) (hf : ∀ R, 0 ≤ f R)
    {t B : ℚ} (ht : 0 < t) (hB : subsetMean r f ≤ B) :
    subsetMean r (fun R => if t < f R then 1 else 0) ≤ B / t := by
  apply le_trans _ (div_le_div_of_nonneg_right hB ht.le)
  refine (mean_mono r (g := fun R => if t ≤ f R then 1 else 0) ?_).trans
    (subset_mean_tail_le r f hf ht)
  intro R
  by_cases h : t < f R
  · simp [h,h.le]
  · split_ifs <;> norm_num

variable {H : Matrix I I ℚ}

theorem sampled_offdiag_nonneg (H : Matrix I I ℚ) (R : Finset I) :
    0 ≤ sampledOffdiagSq H R := by
  apply sum_nonneg
  intro A _
  apply sum_nonneg
  intro B _
  split_ifs <;> positivity

theorem sampled_coupling_nonneg (H : Matrix I I ℚ) (R : Finset I) :
    0 ≤ sampledCouplingSq H R :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))

/-- The probability that one of the three squared Gram estimates exceeds its threshold. -/
theorem sampled_gram_failure_le (h : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) {d f k : ℚ} (hd : 0 < d) (hf : 0 < f) (hk : 0 < k) :
    let n := order I
    let p : ℚ := r / n
    subsetMean r (fun R => if d^2 < sampledDoubleMass H R ∨
        f^2 < sampledOffdiagSq H R ∨ k^2 < sampledCouplingSq H R then 1 else 0) ≤
      (n^3 * p^5 + n^4 * p^6) / d^2 +
      (n^3 * p^5 + n^4 * p^6 + n^3 * p^6 + 4 * n^3 * p^7 + 12 * n^5 * p^8) / f^2 +
      (24 * n^3 * p^4 * (n * p^2 + 4 * p)) / k^2 := by
  dsimp only
  let u (R : Finset I) : ℚ := if d^2 < sampledDoubleMass H R then 1 else 0
  let v (R : Finset I) : ℚ := if f^2 < sampledOffdiagSq H R then 1 else 0
  let w (R : Finset I) : ℚ := if k^2 < sampledCouplingSq H R then 1 else 0
  have hl (R : Finset I) : (if d^2 < sampledDoubleMass H R ∨
      f^2 < sampledOffdiagSq H R ∨ k^2 < sampledCouplingSq H R then (1 : ℚ) else 0) ≤
      u R + v R + w R := by
    by_cases h₁ : d^2 < sampledDoubleMass H R <;> by_cases h₂ : f^2 < sampledOffdiagSq H R <;>
      by_cases h₃ : k^2 < sampledCouplingSq H R <;> norm_num [u,v,w,h₁,h₂,h₃]
  refine (mean_mono r hl).trans ?_
  rw [mean_add, mean_add]
  exact add_le_add (add_le_add
    (mean_strict_tail r (sampledDoubleMass H) (sampled_double_mass_nonneg H)
      (sq_pos_of_pos hd) (sampled_double_mass_mean_le h r hr))
    (mean_strict_tail r (sampledOffdiagSq H) (sampled_offdiag_nonneg H)
      (sq_pos_of_pos hf) (sampled_offdiag_mean_le h r hr)))
    (mean_strict_tail r (sampledCouplingSq H) (sampled_coupling_nonneg H)
      (sq_pos_of_pos hk) (sampled_coupling_mean_le h r hr))

/-- The probability that the sampled exceptional four-sets are not pairwise disjoint. -/
theorem sampled_exceptional_intersection_failure_le (h : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) :
    let n := order I
    let p : ℚ := r / n
    subsetMean r (fun R => @ite ℚ
      (¬ (sampledExceptional H R : Set (Finset I)).Pairwise Disjoint)
      (Classical.propDecidable _) 1 0) ≤
        ∑ j ∈ Icc 1 3, 16 * (4 : ℕ).choose j * n^(6-j) * p^(8-j) := by
  classical
  dsimp only
  let hcnt (j : ℕ) (R : Finset I) : ℚ := (sampledExceptionalOverlap H R j : ℚ)
  have hpoint (R : Finset I) :
      @ite ℚ (¬ (sampledExceptional H R : Set (Finset I)).Pairwise Disjoint)
        (Classical.propDecidable _) 1 0 ≤ ∑ j ∈ Icc 1 3, hcnt j R := by
    by_cases hbad : ¬ (sampledExceptional H R : Set (Finset I)).Pairwise Disjoint
    · rw [ite_eq_left hbad]
      have hex : ∃ Q ∈ sampledExceptional H R, ∃ T ∈ sampledExceptional H R,
          Q ≠ T ∧ ¬ Disjoint Q T := by
        by_contra! hsep
        exact hbad (fun Q hQ T hT hne => hsep Q hQ T hT hne)
      obtain ⟨Q,hQ,T,hT,hQT,hdis⟩ := hex
      let j := (Q ∩ T).card
      have hQc := ((mem_exceptional H Q).mp ((mem_sampled_exceptional H R Q).mp hQ).1).1
      have hTc := ((mem_exceptional H T).mp ((mem_sampled_exceptional H R T).mp hT).1).1
      have hj₀ : 0 < j := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hdis)
      have hj₁ : j ≤ 4 := hQc ▸ card_le_card (inter_subset_left : Q ∩ T ⊆ Q)
      have hj₂ : j ≠ 4 := by
        intro he
        have ha := eq_of_subset_of_card_le (inter_subset_left : Q ∩ T ⊆ Q) (by omega)
        have hb := eq_of_subset_of_card_le (inter_subset_right : Q ∩ T ⊆ T) (by omega)
        exact hQT (ha.symm.trans hb)
      have hj : j ∈ Icc 1 3 := mem_Icc.mpr ⟨by omega, by omega⟩
      have hloc : 1 ≤ ((sampledExceptional H R).filter (fun T => (Q ∩ T).card = j)).card :=
        card_pos.mpr ⟨T, mem_filter.mpr ⟨hT,rfl⟩⟩
      have hc : 1 ≤ sampledExceptionalOverlap H R j :=
        hloc.trans (single_le_sum (f := fun Q =>
          ((sampledExceptional H R).filter (fun T => (Q ∩ T).card = j)).card)
          (fun _ _ => Nat.zero_le _) hQ)
      have hc' : (1 : ℚ) ≤ (sampledExceptionalOverlap H R j : ℚ) := by exact_mod_cast hc
      exact hc'.trans (single_le_sum (f := fun j => hcnt j R)
        (fun j _ => Nat.cast_nonneg _) hj)
    · rw [ite_eq_right hbad]
      exact sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine (mean_mono r hpoint).trans ?_
  rw [subset_mean_sum_comm]
  exact sum_le_sum (fun j hj => sampled_exceptional_overlap_mean_le h r hr (mem_Icc.mp hj).2)

end WholeLines
