import ListRepair.NestedCounting

open Finset

namespace ListRepair

noncomputable section

open Classical

namespace Nested

def rowsBefore (P : ErasureProblem) (t : ℕ) : Finset (Fin P.n) :=
  univ.filter (fun i => (P.rowHoles i).card < t)

def bandCoordinates (P : ErasureProblem) (t : ℕ) : Finset (Fin P.n) :=
  (rowsBefore P (2 * t)).biUnion P.rowHoles

def bandBudget (P : ErasureProblem) (t : ℕ) : ℕ :=
  (2 * t * (P.n - (rowsBefore P t).card)) / P.n

theorem bandCoordinates_card_le (P : ErasureProblem) (hnest : P.Nested) (t : ℕ) :
    (bandCoordinates P t).card ≤ 2 * t := by
  by_cases h : (rowsBefore P (2 * t)).Nonempty
  · obtain ⟨i, hi, hmax⟩ := (rowsBefore P (2 * t)).exists_max_image
      (fun j => (P.rowHoles j).card) h
    have hsub : bandCoordinates P t ⊆ P.rowHoles i := by
      intro j hj
      obtain ⟨a, ha, hja⟩ := mem_biUnion.mp hj
      rcases hnest a i with hle | hle
      · exact hle hja
      · rwa [eq_of_subset_of_card_le hle (hmax a ha)]
    exact (card_le_card hsub).trans (mem_filter.mp hi).2.le
  · simp [bandCoordinates, not_nonempty_iff_eq_empty.mp h]

theorem band_refinement_card_le (P : ErasureProblem) (hnest : P.Nested)
    (t : ℕ) (ht : 0 < t) (L : Finset (BitSquare P.n))
    (hL : ∀ H ∈ L, PartialCompletion P (rowsBefore P (2 * t)) H) :
    (L.image (rowsAt (rowsBefore P (2 * t)))).card ≤
      (L.image (rowsAt (rowsBefore P t))).card * 2 ^ (bandBudget P t ^ 2) := by
  let A := rowsBefore P t
  let A' := rowsBefore P (2 * t)
  let T := A' \ A
  let S := bandCoordinates P t
  let m := bandBudget P t
  have hAA : A ⊆ A' := by
    intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hset : A ∪ T = A' := by
    ext i
    simp only [T, mem_union, mem_sdiff]
    constructor
    · exact fun h => h.elim (fun ha => hAA ha) And.left
    · intro hi
      by_cases ha : i ∈ A
      · exact Or.inl ha
      · exact Or.inr ⟨hi, ha⟩
  apply card_image_le_mul_fibers L (rowsAt A) (rowsAt A')
  intro x hx
  obtain ⟨H, hH, hHx⟩ := mem_image.mp hx
  let F := L.filter fun G => rowsAt A G = x
  have hHF : H ∈ F := mem_filter.mpr ⟨hH, hHx⟩
  have hf (K) (hK : K ∈ F) : PartialCompletion P (A ∪ T) K :=
    hset.symm ▸ hL K (mem_filter.mp hK).1
  have hagree (K) (hK : K ∈ F) : ∀ i ∈ A, K i = H i :=
    rowsAt_eq_iff.mp ((mem_filter.mp hK).2.trans hHx.symm)
  have hd : Module.finrank ℝ (differenceSpace S A H) ≤ m := by
    apply (Nat.le_div_iff_mul_le P.positive).mpr
    exact (differenceSpace_dim_le P.positive S A (fun i hi j hj => (hL H hH).2 i (hAA hi) j (hAA hj))).trans
      (Nat.mul_le_mul_right _ (bandCoordinates_card_le P hnest t))
  have h := band_extension_card_le S T A F H hHF hf hagree
    (fun i hi => (mem_sdiff.mp hi).2)
    (fun i hi j hj => mem_biUnion.mpr ⟨i, (mem_sdiff.mp hi).1, hj⟩) m hd
  rw [hset] at h
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [pow_two]
  exact Nat.mul_le_mul_left _ hd

private theorem dyadic_sum (N : ℕ) : ∑ j ∈ range N, (2 : ℕ) ^ j = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ]
    have h : 0 < (2 : ℕ) ^ N := by positivity
    omega

private theorem dyadic_sum_le (f N : ℕ) :
    (∑ j ∈ range N, if (2 : ℕ) ^ j ≤ f then 2 ^ j else 0) ≤ 2 * f := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have hsum :
          (∑ j ∈ range N, if (2 : ℕ) ^ j ≤ f then 2 ^ j else 0) ≤ 2 ^ N - 1 :=
        (sum_le_sum fun j _ => by split <;> simp).trans_eq (dyadic_sum N)
      omega
    · simpa using ih

private theorem tail_count (P : ErasureProblem) (t : ℕ) :
    (∑ i : Fin P.n, if t ≤ (P.rowHoles i).card then (1 : ℕ) else 0) =
      P.n - (rowsBefore P t).card := by
  rw [← sum_filter]
  have he : (univ.filter fun i => t ≤ (P.rowHoles i).card) = (rowsBefore P t)ᶜ := by
    ext i
    simp [rowsBefore]
  rw [he]
  simp [card_compl]

private theorem holes_eq (P : ErasureProblem) :
    P.holes = ((∑ i, (P.rowHoles i).card : ℕ) : ℚ) := by
  push_cast
  unfold ErasureProblem.holes size rowCount
  apply sum_congr rfl
  intro i _
  rw [show ((P.rowHoles i).card : ℚ) = ∑ _ ∈ P.rowHoles i, (1 : ℚ) by simp]
  rw [ErasureProblem.rowHoles, sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : P.entries i j = none <;> simp [indicator, h]

/-- The total of the dyadic dimension caps is at most four times the
linear hole budget. -/
theorem sum_bandBudget_le (P : ErasureProblem) (B N : ℕ)
    (hB : P.holes ≤ (B : ℚ) * P.n) :
    ∑ j ∈ range N, bandBudget P (2 ^ j) ≤ 4 * B := by
  let f (i : Fin P.n) := (P.rowHoles i).card
  have hmass : ∑ i, f i ≤ B * P.n := by
    rw [holes_eq] at hB
    exact_mod_cast hB
  have htail (t : ℕ) :
      (∑ i : Fin P.n, if t ≤ f i then t else 0) =
        t * (P.n - (rowsBefore P t).card) := by
    rw [← tail_count P t, mul_sum]
    exact sum_congr rfl (fun i _ => by split_ifs <;> simp)
  apply Nat.le_of_mul_le_mul_right _ P.positive
  calc
    _ = ∑ j ∈ range N, bandBudget P (2 ^ j) * P.n := sum_mul ..
    _ ≤ ∑ j ∈ range N, 2 * (2 ^ j * (P.n - (rowsBefore P (2 ^ j)).card)) := by
      apply sum_le_sum
      intro j _
      simpa [bandBudget, mul_assoc] using
        Nat.div_mul_le_self (2 * 2 ^ j * (P.n - (rowsBefore P (2 ^ j)).card)) P.n
    _ = 2 * ∑ i : Fin P.n, ∑ j ∈ range N, if (2 : ℕ) ^ j ≤ f i then 2 ^ j else 0 := by
      simp_rw [← htail, ← mul_sum]
      rw [sum_comm]
    _ ≤ 2 * ∑ i : Fin P.n, 2 * f i :=
      Nat.mul_le_mul_left _ (sum_le_sum fun i _ => dyadic_sum_le (f i) N)
    _ ≤ (4 * B) * P.n := by
      rw [← mul_sum, ← mul_assoc]
      exact (Nat.mul_le_mul_left _ hmass).trans_eq (by ring)

private theorem prefix_card_le (P : ErasureProblem) (hnest : P.Nested)
    (L : Finset (BitSquare P.n)) (hL : ∀ H ∈ L, P.completes H) (N : ℕ) :
    (L.image (rowsAt (rowsBefore P (2 ^ N)))).card ≤
      2 ^ (∑ j ∈ range N, bandBudget P (2 ^ j) ^ 2) := by
  induction N with
  | zero =>
    rw [pow_zero, range_zero, sum_empty, pow_zero]
    apply card_le_one.mpr
    intro X hX Y hY
    obtain ⟨H, hH, rfl⟩ := mem_image.mp hX
    obtain ⟨K, hK, rfl⟩ := mem_image.mp hY
    apply rowsAt_eq_iff.mpr
    intro i hi
    have hc : (P.rowHoles i).card = 0 := by
      have h := (mem_filter.mp hi).2
      omega
    exact funext fun j => row_agrees_outside_holes ((hL H hH).2 i j) ((hL K hK).2 i j)
      (by simp [card_eq_zero.mp hc])
  | succ N ih =>
    rw [pow_succ, mul_comm (2 ^ N) 2, sum_range_succ, pow_add]
    exact (band_refinement_card_le P hnest (2 ^ N) (by positivity) L
      (fun H hH => partial_of_completes (hL H hH))).trans
      (Nat.mul_le_mul_right _ ih)

end Nested

/-- Nested row holes with a linear hole budget admit a bounded number of
labelled Hadamard completions. -/
theorem nested_completion_card_le (P : ErasureProblem) (hnest : P.Nested)
    (B : ℕ) (_hB : 1 ≤ B) (hholes : P.holes ≤ (B : ℚ) * P.n)
    (L : Finset (Nested.BitSquare P.n)) (hL : ∀ H ∈ L, P.completes H) :
    L.card ≤ 2 ^ (16 * B ^ 2) := by
  let k (j : ℕ) := Nested.bandBudget P (2 ^ j)
  let J := range P.n
  have hrows : Nested.rowsBefore P (2 ^ P.n) = univ := by
    ext i
    have hi : (P.rowHoles i).card ≤ P.n := by simpa using card_le_univ (P.rowHoles i)
    simp [Nested.rowsBefore, hi.trans_lt (Nat.lt_two_pow_self (n := P.n))]
  have hp := Nested.prefix_card_le P hnest L hL P.n
  rw [hrows, show Nested.rowsAt (univ : Finset (Fin P.n)) = id by
    funext H i; simp [Nested.rowsAt], image_id] at hp
  refine hp.trans (Nat.pow_le_pow_right (by decide) ?_)
  change (∑ j ∈ J, k j ^ 2) ≤ _
  have hs : ∑ j ∈ J, k j ≤ 4 * B := Nested.sum_bandBudget_le P B P.n hholes
  calc
    _ ≤ ∑ j ∈ J, k j * (4 * B) := by
      apply sum_le_sum
      intro j hj
      rw [pow_two]
      exact Nat.mul_le_mul_left _ ((single_le_sum (fun _ _ => Nat.zero_le _) hj).trans hs)
    _ ≤ (4 * B) * (4 * B) := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hs
    _ = 16 * B ^ 2 := by ring

end

end ListRepair
