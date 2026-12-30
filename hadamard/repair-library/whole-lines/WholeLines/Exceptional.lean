import WholeLines.SampledFrame

/-! Counts and coupling for the exceptional four-sets in the row sample. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]

def quartic (H : Matrix I I ℚ) (Q : Finset I) : ℚ :=
  (∑ j, ∏ i ∈ Q, H i j) / order I

noncomputable def exceptional (H : Matrix I I ℚ) : Finset (Finset I) := by
  classical
  exact (univ.powersetCard 4).filter (fun Q => 1 / 2 < |quartic H Q|)

omit [LinearOrder I] in
@[simp]
theorem mem_exceptional (H : Matrix I I ℚ) (Q : Finset I) :
    Q ∈ exceptional H ↔ Q.card = 4 ∧ 1 / 2 < |quartic H Q| := by
  classical
  simp [exceptional]

noncomputable def sampledExceptional (H : Matrix I I ℚ) (R : Finset I) : Finset (Finset I) := by
  classical
  exact (exceptional H).filter (· ⊆ R)

@[simp]
theorem mem_sampled_exceptional (H : Matrix I I ℚ) (R Q : Finset I) :
    Q ∈ sampledExceptional H R ↔ Q ∈ exceptional H ∧ Q ⊆ R := by
  classical
  simp only [sampledExceptional, mem_filter]

variable {H : Matrix I I ℚ}

theorem quartic_union_pairs {A B : PairIndex I}
    (hd : Disjoint (pairLabels A) (pairLabels B)) :
    quartic H (pairLabels A ∪ pairLabels B) = pairGram H A B := by
  unfold quartic pairGram correlation
  congr 1
  apply sum_congr rfl
  intro j _
  rw [prod_union hd]
  simp [pairLabels, prod_pair (pair_order A).ne, prod_pair (pair_order B).ne, pairProduct]

theorem quartic_insert_triple (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : d ∉ ({a,b,c} : Finset I)) :
    quartic H (insert d {a,b,c}) = correlation H a b c d := by
  unfold quartic correlation
  congr 1
  apply sum_congr rfl
  intro j _
  rw [prod_insert hd, prod_insert (by simp [hab,hac]), prod_pair hbc]
  unfold pairProduct
  ring

theorem triple_extension_count (h : ButsonTowers.IsHadamard H) {T : Finset I} (hT : T.card = 3) :
    ((exceptional H).filter (fun Q => T ⊆ Q)).card ≤ 4 := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hT
  let T : Finset I := {a,b,c}
  let D := univ.filter (fun d => d ∉ T ∧ 1 / 2 < |correlation H a b c d|)
  have hsub : (exceptional H).filter (fun Q => T ⊆ Q) ⊆ D.image (fun d => insert d T) := by
    intro Q hQ
    have hTQ := (mem_filter.mp hQ).2
    obtain ⟨hQc,hQe⟩ := (mem_exceptional H Q).mp (mem_filter.mp hQ).1
    have hc : (Q \ T).card = 1 := by rw [card_sdiff_of_subset hTQ, hQc, hT]
    obtain ⟨d, hd⟩ := card_eq_one.mp hc
    have hdm : d ∈ Q \ T := by simp [hd]
    have hn := (mem_sdiff.mp hdm).2
    have hQe' : Q = insert d T := by
      rw [← sdiff_union_of_subset hTQ, hd]
      simp
    refine mem_image.mpr ⟨d, mem_filter.mpr ⟨mem_univ _, hn, ?_⟩, hQe'.symm⟩
    rwa [hQe', quartic_insert_triple a b c d hab hac hbc hn] at hQe
  have hsum : ∑ d, correlation H a b c d ^ 2 = 1 := by
    simpa only [← correlation_reverse H a b c, ← pow_two, correlation_star h, ite_eq_left rfl,
      ite_true] using star_resolution h a b a b c
  have hmass : (D.card : ℚ) * (1 / 4) ≤ 1 := by
    calc
      _ = ∑ _d ∈ D, (1 / 4 : ℚ) := by simp
      _ ≤ ∑ d ∈ D, correlation H a b c d ^ 2 := by
        apply sum_le_sum
        intro d hd
        have he := (mem_filter.mp hd).2.2
        rw [← sq_abs]
        nlinarith [abs_nonneg (correlation H a b c d)]
      _ ≤ _ := hsum ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact (card_le_card hsub).trans (card_image_le.trans (by
    have hl : (D.card : ℚ) ≤ 4 := by linarith
    exact_mod_cast hl))

theorem exceptional_extensions_card (h : ButsonTowers.IsHadamard H)
    (T : Finset I) (hT : T.card ≤ 3) :
    ((exceptional H).filter (fun Q => T ⊆ Q)).card ≤ 4 * (Fintype.card I)^(3 - T.card) := by
  classical
  suffices step : ∀ k (T : Finset I), T.card + k = 3 →
      ((exceptional H).filter (fun Q => T ⊆ Q)).card ≤ 4 * (Fintype.card I)^k by
    exact step _ _ (by omega)
  intro k
  induction k with
  | zero =>
    intro T ht
    simpa using triple_extension_count h (T := T) (by omega)
  | succ k ih =>
    intro T ht
    let Y := (univ : Finset I) \ T
    let F (y : I) := (exceptional H).filter (fun Q => insert y T ⊆ Q)
    have hsub : (exceptional H).filter (fun Q => T ⊆ Q) ⊆ Y.biUnion F := by
      intro Q hQ
      obtain ⟨he,hTQ⟩ := mem_filter.mp hQ
      have hQc := ((mem_exceptional H Q).mp he).1
      have hp : (Q \ T).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hTQ, hQc]
        omega
      obtain ⟨y, hy⟩ := hp
      obtain ⟨hyQ, hyT⟩ := mem_sdiff.mp hy
      exact mem_biUnion.mpr ⟨y, by simp [Y, hyT], mem_filter.mpr ⟨he, insert_subset hyQ hTQ⟩⟩
    calc
      _ ≤ (Y.biUnion F).card := card_le_card hsub
      _ ≤ ∑ y ∈ Y, (F y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ Y, 4 * (Fintype.card I)^k := by
        apply sum_le_sum
        intro y hy
        have hyt := (mem_sdiff.mp hy).2
        exact ih (insert y T) (by rw [card_insert_of_notMem hyt]; omega)
      _ ≤ (Fintype.card I) * (4 * (Fintype.card I)^k) := by
        simp only [sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_univ _)
      _ = _ := by rw [pow_succ]; ring

theorem exceptional_card_le (h : ButsonTowers.IsHadamard H) :
    (exceptional H).card ≤ 4 * (Fintype.card I)^3 := by
  simpa using exceptional_extensions_card h ∅ (by simp)

theorem sampled_exceptional_count_mean_le (h : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) :
    subsetMean r (fun R => ((sampledExceptional H R).card : ℚ)) ≤
      4 * (order I)^3 * ((r : ℚ) / order I)^4 := by
  classical
  have he (R : Finset I) : ((sampledExceptional H R).card : ℚ) =
      ∑ Q ∈ exceptional H, if Q ⊆ R then 1 else 0 := by
    rw [← sum_filter]
    simp [sampledExceptional]
  simp_rw [he]
  rw [subset_mean_sum_fixed_size (exceptional H) r 4 hr (fun Q => Q) (fun _ => 1)
    (fun Q hQ => ((mem_exceptional H Q).mp hQ).1)]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have hc : ((exceptional H).card : ℚ) ≤ 4 * (order I)^3 := by
    exact_mod_cast exceptional_card_le h
  rw [mul_comm (4 * (order I)^3)]
  exact mul_le_mul (inclusion_le_pow hr 4) hc (Nat.cast_nonneg _) (by positivity)

end WholeLines
