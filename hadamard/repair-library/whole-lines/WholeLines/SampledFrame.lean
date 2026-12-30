import WholeLines.Sampling

/-! Entries, row masses, and the subcritical mean of the centered pair Gram. -/

open Finset

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]

def pairLabels (A : PairIndex I) : Finset I := {A.val.1, A.val.2}

theorem pair_order (A : PairIndex I) : A.val.1 < A.val.2 :=
  (mem_filter.mp A.property).2

@[simp]
theorem pair_labels_card (A : PairIndex I) : (pairLabels A).card = 2 := by
  simp [pairLabels, (pair_order A).ne]

theorem pair_labels_injective : Function.Injective (pairLabels (I := I)) := by
  intro A B h
  have hA := pair_order A
  have hB := pair_order B
  have h₁ : A.val.1 = B.val.1 ∨ A.val.1 = B.val.2 := by
    have hh : A.val.1 ∈ pairLabels B := h ▸ (by simp [pairLabels] :
      A.val.1 ∈ pairLabels A)
    simpa [pairLabels] using hh
  have h₂ : A.val.2 = B.val.1 ∨ A.val.2 = B.val.2 := by
    have hh : A.val.2 ∈ pairLabels B := h ▸ (by simp [pairLabels] :
      A.val.2 ∈ pairLabels A)
    simpa [pairLabels] using hh
  apply Subtype.ext
  apply Prod.ext
  · rcases h₁ with e | e
    · exact e
    · rcases h₂ with f | f <;> order
  · rcases h₂ with e | e
    · rcases h₁ with f | f <;> order
    · exact e

/-- The unordered pair with the given two distinct labels. -/
def orderedPair (i j : I) (h : i ≠ j) : PairIndex I :=
  ⟨(min i j, max i j), mem_filter.mpr ⟨mem_univ _, min_lt_max.mpr h⟩⟩

@[simp]
theorem ordered_pair_labels (i j : I) (h : i ≠ j) :
    pairLabels (orderedPair i j h) = {i, j} := by
  rcases lt_or_gt_of_ne h with hij | hji
  · simp [pairLabels, orderedPair, min_eq_left hij.le, max_eq_right hij.le]
  · ext k
    simp [pairLabels, orderedPair, min_eq_right hji.le, max_eq_left hji.le, or_comm]

theorem pair_index_card :
    Fintype.card (PairIndex I) = (Fintype.card I).choose 2 := by
  classical
  rw [← card_univ, ← card_univ, ← card_powersetCard]
  refine card_bij (fun A _ => pairLabels A) (fun A _ => ?_) ?_ ?_
  · simp
  · exact fun _ _ _ _ h => pair_labels_injective h
  · intro Q hQ
    obtain ⟨i, j, hij, he⟩ := card_eq_two.mp (mem_powersetCard.mp hQ).2
    exact ⟨orderedPair i j hij, mem_univ _, (ordered_pair_labels i j hij).trans he.symm⟩

def centeredGram (H : Matrix I I ℚ) : Matrix (PairIndex I) (PairIndex I) ℚ :=
  pairGram H - 1

variable (H : Matrix I I ℚ)

theorem gram_symm (A B : PairIndex I) : pairGram H A B = pairGram H B A :=
  correlation_reverse _ _ _ _ _

theorem centered_gram_symm (A B : PairIndex I) : centeredGram H A B = centeredGram H B A := by
  simp [centeredGram, gram_symm H A B, Matrix.one_apply, eq_comm]

variable {H}

@[simp]
theorem centered_gram_diag (h : ButsonTowers.IsHadamard H) (A : PairIndex I) :
    centeredGram H A A = 0 := by
  simp [centeredGram, pairGram, correlation_star h]

theorem gram_ordered_pair (A : PairIndex I) (i j : I) (hij : i ≠ j) :
    pairGram H A (orderedPair i j hij) = correlation H A.val.1 A.val.2 i j := by
  rcases lt_or_gt_of_ne hij with hi | hi
  · simp [pairGram, orderedPair, min_eq_left hi.le, max_eq_right hi.le]
  · simp [pairGram, orderedPair, min_eq_right hi.le, max_eq_left hi.le,
      correlation_swap_right H A.val.1 A.val.2 j i]

theorem gram_two_ordered_pairs (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l) :
    pairGram H (orderedPair i j hij) (orderedPair k l hkl) = correlation H i j k l := by
  rw [gram_ordered_pair, correlation_reverse H]
  rcases lt_or_gt_of_ne hij with hi | hi
  · simp [orderedPair, min_eq_left hi.le, max_eq_right hi.le, correlation_reverse H k l i j]
  · simp [orderedPair, min_eq_right hi.le, max_eq_left hi.le,
      correlation_swap_right H k l j i, correlation_reverse H k l i j]

theorem exists_ordered_pair (A : PairIndex I) {v : I} (hv : v ∈ pairLabels A) :
    ∃ (i : I) (h : v ≠ i), orderedPair v i h = A := by
  simp only [pairLabels, mem_insert, mem_singleton] at hv
  rcases hv with hv | hv
  · exact ⟨A.val.2, hv.trans_ne (pair_order A).ne,
      pair_labels_injective (by rw [ordered_pair_labels, hv]; rfl)⟩
  · exact ⟨A.val.1, hv.trans_ne (pair_order A).ne',
      pair_labels_injective (by rw [ordered_pair_labels, hv, pairLabels, Finset.pair_comm])⟩

theorem centered_gram_zero_of_shared (h : ButsonTowers.IsHadamard H)
    {A B : PairIndex I} {v : I} (ha : v ∈ pairLabels A) (hb : v ∈ pairLabels B) :
    centeredGram H A B = 0 := by
  obtain ⟨i, hi, rfl⟩ := exists_ordered_pair A ha
  obtain ⟨j, hj, rfl⟩ := exists_ordered_pair B hb
  by_cases he : i = j
  · subst j
    exact centered_gram_diag h _
  · have hab : orderedPair v i hi ≠ orderedPair v j hj := by
      intro e
      have hl := congrArg pairLabels e
      simp only [ordered_pair_labels] at hl
      have hm : i ∈ ({v, j} : Finset I) := hl ▸ (by simp : i ∈ ({v, i} : Finset I))
      simp [hi.symm, he] at hm
    simp [centeredGram, gram_two_ordered_pairs, correlation_star h, hab, he]

theorem centered_gram_disjoint_of_ne_zero (h : ButsonTowers.IsHadamard H)
    {A B : PairIndex I} (hw : centeredGram H A B ≠ 0) :
    Disjoint (pairLabels A) (pairLabels B) :=
  disjoint_left.mpr (fun _ ha hb => hw (centered_gram_zero_of_shared h ha hb))

theorem centered_row_mass (h : ButsonTowers.IsHadamard H) (A : PairIndex I) :
    (∑ B, centeredGram H A B ^ 2) = order I / 2 - 1 := by
  have he := congrArg (fun M : Matrix (PairIndex I) (PairIndex I) ℚ => M A A)
    (centered_pair_gram_square H h)
  change (centeredGram H * centeredGram H) A A =
    ((order I / 2 - 2) • centeredGram H + (order I / 2 - 1) •
      (1 : Matrix (PairIndex I) (PairIndex I) ℚ)) A A at he
  simpa [Matrix.mul_apply, Matrix.smul_apply, centered_gram_diag h,
    ← centered_gram_symm H A, pow_two] using he

theorem centered_star_mass_le (h : ButsonTowers.IsHadamard H)
    (A : PairIndex I) (v : I) :
    (∑ B ∈ univ.filter (fun B : PairIndex I => v ∈ pairLabels B),
      centeredGram H A B ^ 2) ≤ 1 := by
  classical
  let f (i : {i : I // i ≠ v}) := orderedPair v i.val i.property.symm
  have himage : (univ : Finset {i : I // i ≠ v}).image f =
      univ.filter (fun B : PairIndex I => v ∈ pairLabels B) := by
    ext B
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      simp [f]
    · intro hv
      obtain ⟨i, hi, rfl⟩ := exists_ordered_pair B hv
      exact ⟨⟨i, hi.symm⟩, rfl⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hl := congrArg pairLabels he
    have hm : i.val ∈ pairLabels (f j) := hl ▸ (by simp [f] : i.val ∈ pairLabels (f i))
    exact Subtype.ext (by simpa [f, i.property] using hm)
  have hm (i : {i : I // i ≠ v}) :
      centeredGram H A (f i) ^ 2 ≤ correlation H A.val.1 A.val.2 v i.val ^ 2 := by
    by_cases he : A = f i
    · simp [he, centered_gram_diag h, sq_nonneg]
    · simp [centeredGram, he, f, gram_ordered_pair]
  have hsum : ∑ i, correlation H A.val.1 A.val.2 v i ^ 2 = 1 := by
    have hh := star_resolution h A.val.1 A.val.2 A.val.1 A.val.2 v
    simpa only [← correlation_reverse H A.val.1 A.val.2 v, ← pow_two,
      correlation_star h, ite_eq_left rfl, ite_true] using hh
  rw [← himage, sum_image hinj.injOn]
  calc
    _ ≤ ∑ i : {i : I // i ≠ v}, correlation H A.val.1 A.val.2 v i.val ^ 2 :=
      sum_le_sum (fun i _ => hm i)
    _ = ∑ i ∈ univ.filter (fun i : I => i ≠ v), correlation H A.val.1 A.val.2 v i ^ 2 := by
      exact (sum_subtype (p := fun i : I => i ≠ v) (univ.filter fun i => i ≠ v)
        (by simp) (fun i => correlation H A.val.1 A.val.2 v i ^ 2)).symm
    _ ≤ _ := hsum ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _)

def sampledPairs (R : Finset I) : Finset (PairIndex I) :=
  univ.filter (fun A => pairLabels A ⊆ R)

@[simp]
theorem mem_sampled_pairs (R : Finset I) (A : PairIndex I) :
    A ∈ sampledPairs R ↔ pairLabels A ⊆ R := by simp [sampledPairs]

theorem sampled_pairs_card (R : Finset I) :
    (sampledPairs R).card = R.card.choose 2 := by
  classical
  rw [← card_powersetCard]
  refine card_bij (fun A _ => pairLabels A) (fun A hA => ?_) ?_ ?_
  · simp [(mem_sampled_pairs R A).mp hA]
  · exact fun _ _ _ _ h => pair_labels_injective h
  · intro Q hQ
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hQ
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hcard
    refine ⟨orderedPair i j hij, (mem_sampled_pairs R _).mpr ?_, (ordered_pair_labels i j hij).trans he.symm⟩
    simpa [← he] using hsub

/-- The expected square of the Frobenius norm before the column restriction. -/
theorem sampled_frobenius_mean (h : ButsonTowers.IsHadamard H)
    (r : ℕ) (hr : r ≤ Fintype.card I) :
    subsetMean r (fun R =>
      ∑ A ∈ sampledPairs R, ∑ B ∈ sampledPairs R, centeredGram H A B ^ 2) =
      inclusion (Fintype.card I) r 4 * (Fintype.card I).choose 2 * (order I / 2 - 1) := by
  classical
  let W := centeredGram H
  let S := univ.filter (fun AB : PairIndex I × PairIndex I =>
    Disjoint (pairLabels AB.1) (pairLabels AB.2))
  have he (R : Finset I) :
      (∑ A ∈ sampledPairs R, ∑ B ∈ sampledPairs R, W A B ^ 2) =
      ∑ AB ∈ S, if pairLabels AB.1 ∪ pairLabels AB.2 ⊆ R then W AB.1 AB.2 ^ 2 else 0 := by
    simp only [S, sum_filter, Fintype.sum_prod_type, sampledPairs]
    apply sum_congr rfl
    intro A _
    rw [← sum_filter]
    by_cases ha : pairLabels A ⊆ R
    · simp only [ha, ite_true, sum_filter]
      apply sum_congr rfl
      intro B _
      by_cases hd : Disjoint (pairLabels A) (pairLabels B)
      · simp [hd, union_subset_iff, ha]
      · have hz : W A B = 0 := by
          by_contra hn
          exact hd (centered_gram_disjoint_of_ne_zero h hn)
        simp [hd, hz]
    · simp only [ha, ite_false]
      symm
      apply sum_eq_zero
      intro B _
      simp [union_subset_iff, ha]
  change subsetMean r (fun R => ∑ A ∈ sampledPairs R, ∑ B ∈ sampledPairs R, W A B ^ 2) = _
  simp_rw [he]
  rw [subset_mean_sum_fixed_size S r 4 hr]
  · have hmass : (∑ AB ∈ S, W AB.1 AB.2 ^ 2) = (Fintype.card I).choose 2 * (order I / 2 - 1) := by
      rw [sum_filter]
      have hconst (A B : PairIndex I) :
          (if Disjoint (pairLabels A) (pairLabels B) then W A B ^ 2 else 0) = W A B ^ 2 := by
        split_ifs with hd
        · rfl
        · have hz : W A B = 0 := by
            by_contra hn
            exact hd (centered_gram_disjoint_of_ne_zero h hn)
          simp [hz]
      simp only [hconst, Fintype.sum_prod_type, centered_row_mass h, sum_const, card_univ,
        nsmul_eq_mul, pair_index_card, W]
    rw [hmass, mul_assoc]
  · intro AB hAB
    rw [card_union_of_disjoint (mem_filter.mp hAB).2, pair_labels_card, pair_labels_card]

end WholeLines
