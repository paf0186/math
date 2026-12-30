import WholeLines.Bernoulli
import WholeLines.Coupling

/-! Intersections of two distinct closed row quadruples. -/
open Finset
noncomputable section
namespace WholeLines.Bernoulli

variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}

theorem closed_exceptional (hh : ButsonTowers.IsHadamard H) :
    closedSets H ⊆ exceptional H := by
  intro Q hQ
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hh.1
  obtain ⟨hq,he⟩ := mem_closedSets.mp hQ
  refine (mem_exceptional _ _).mpr ⟨hq,?_⟩
  have hn : order I ≠ 0 := by exact_mod_cast hh.1.ne'
  have e : quartic H Q = ∏ i ∈ Q, H i j := by
    unfold quartic
    rw [show (∑ k, ∏ i ∈ Q, H i k) = ∑ _k : I, ∏ i ∈ Q, H i j from
      sum_congr rfl fun k _ => he k j, sum_const, card_univ,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn
  have hsign (i : I) : |H i j| = 1 := by
    rcases hh.2.1 i j with hi|hi <;> simp [hi]
  norm_num [e,abs_prod,hsign]

def overlapError (n p : ℝ) := 16*n^2*p^7 + 24*n*p^6 + 16*n^2*p^8

theorem spill_le (hh : ButsonTowers.IsHadamard H) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (Q : Finset I) (hQ : Q ∈ closedSets H) (S : Finset (Finset I))
    (hs : S ⊆ closedSets H) (hq : Q ∉ S) :
    spill p Q Q S + p^4 * spill p Q ∅ S ≤ overlapError (Fintype.card I) p := by
  have hc := (mem_closedSets.mp hQ).1
  let D := (near Q S).filter fun T => 2 ≤ (Q ∩ T).card
  have h1 : (near Q S).card ≤ 16 * Fintype.card I ^ 2 := by
    have hv := exceptional_meeting_card_le hh Q (j := 1) (by decide)
    rw [hc] at hv
    norm_num [Nat.choose,← mul_assoc] at hv
    refine le_trans (card_le_card ?_) hv
    intro T ht
    obtain ⟨ht',hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨closed_exceptional hh (hs ht'),
      not_disjoint_iff_nonempty_inter.mp hd⟩
  have h2 : D.card ≤ 24 * Fintype.card I := by
    have hv := exceptional_meeting_card_le hh Q (j := 2) (by decide)
    rw [hc] at hv
    norm_num [Nat.choose,← mul_assoc] at hv
    refine le_trans (card_le_card ?_) hv
    intro T ht
    obtain ⟨ht',hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨closed_exceptional hh (hs (mem_filter.mp ht').1),hd⟩
  have ha : spill p Q Q S ≤ (near Q S).card * p^7 + D.card * p^6 := by
    have e : (D.card : ℝ) * p^6 =
        ∑ T ∈ near Q S, if 2 ≤ (Q ∩ T).card then p^6 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    rw [e,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro T ht
    have ht' := (mem_filter.mp ht).1
    have hT := hs ht'
    have hc' := (mem_closedSets.mp hT).1
    have he := card_union_add_card_inter Q T
    have hi : (Q ∩ T).card < 3 := by
      by_contra! hn
      obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq hn
      have hm := (closed_packing hh).partner Q hQ T hT U hu'
        (hu.trans inter_subset_left) (hu.trans inter_subset_right)
      exact hq (hm.symm ▸ ht')
    split
    · exact (pow_le_pow_of_le_one hp hp' (show 6 ≤ (Q ∪ T).card by omega)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [add_zero]
      exact pow_le_pow_of_le_one hp hp' (by omega)
  have hb : spill p Q ∅ S = (near Q S).card * p^4 := by
    unfold spill
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun T ht => by
      rw [empty_union,(mem_closedSets.mp (hs (mem_filter.mp ht).1)).1]
  have hr : ((near Q S).card : ℝ) ≤ 16 * (Fintype.card I:ℝ)^2 := by exact_mod_cast h1
  have hr' : (D.card : ℝ) ≤ 24 * (Fintype.card I:ℝ) := by exact_mod_cast h2
  rw [hb]
  refine (add_le_add_left ha _).trans ?_
  unfold overlapError
  rw [show p^4 * ((near Q S).card * p^4) = (near Q S).card * p^8 by ring]
  gcongr

end WholeLines.Bernoulli
