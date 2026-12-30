import ListRepair.NestedGeometry

open Finset
open scoped InnerProductSpace

namespace ListRepair

noncomputable section

open Classical

def ErasureProblem.rowHoles (P : ErasureProblem) (i : Fin P.n) : Finset (Fin P.n) :=
  univ.filter (fun j => P.entries i j = none)

def ErasureProblem.Nested (P : ErasureProblem) : Prop :=
  ∀ i j, P.rowHoles i ⊆ P.rowHoles j ∨ P.rowHoles j ⊆ P.rowHoles i

namespace Nested

abbrev BitSquare (n : ℕ) := Fin n → Fin n → Bool

/-- The chosen rows agree with the given entries and have diagonal Gram matrix. -/
def PartialCompletion (P : ErasureProblem) (A : Finset (Fin P.n)) (H : BitSquare P.n) : Prop :=
  (∀ i ∈ A, ∀ j b, P.entries i j = some b → H i j = b) ∧
  (∀ i ∈ A, ∀ j ∈ A,
    ⟪rowVector (H i), rowVector (H j)⟫_ℝ = if i = j then (P.n : ℝ) else 0)

theorem PartialCompletion.mono {P : ErasureProblem} {A B : Finset (Fin P.n)}
    {H : BitSquare P.n} (h : PartialCompletion P B H) (hAB : A ⊆ B) :
    PartialCompletion P A H :=
  ⟨fun i hi => h.1 i (hAB hi), fun i hi j hj => h.2 i (hAB hi) j (hAB hj)⟩

theorem partial_of_completes {P : ErasureProblem} {A : Finset (Fin P.n)}
    {H : BitSquare P.n} (h : P.completes H) : PartialCompletion P A H :=
  ⟨fun i _ => h.2 i, fun i _ j _ => row_inner h.1 i j⟩

theorem row_agrees_outside_holes {P : ErasureProblem} {H K : BitSquare P.n} {i j : Fin P.n}
    (hH : ∀ b, P.entries i j = some b → H i j = b)
    (hK : ∀ b, P.entries i j = some b → K i j = b) (hj : j ∉ P.rowHoles i) :
    H i j = K i j := by
  cases he : P.entries i j with
  | none => exact (hj (by simp [ErasureProblem.rowHoles, he])).elim
  | some b => exact (hH b he).trans (hK b he).symm

theorem row_sub_mem_differenceSpace {P : ErasureProblem} {H K G : BitSquare P.n}
    {A S : Finset (Fin P.n)} {i : Fin P.n}
    (hH : PartialCompletion P (insert i A) H) (hK : PartialCompletion P (insert i A) K)
    (hi : i ∉ A) (hs : P.rowHoles i ⊆ S)
    (ha : ∀ a ∈ A, H a = G a) (ha' : ∀ a ∈ A, K a = G a) :
    rowVector (H i) - rowVector (K i) ∈ differenceSpace S A G := by
  apply mem_differenceSpace.mpr
  constructor
  · intro j hj
    have h := row_agrees_outside_holes (hH.1 i (mem_insert_self i A) j)
      (hK.1 i (mem_insert_self i A) j) (fun hmem => hj (hs hmem))
    simp [h]
  · intro a haMem
    have hai : a ≠ i := fun h => hi (h ▸ haMem)
    have hlo := hH.2 a (mem_insert_of_mem haMem) i (mem_insert_self i A)
    have hro := hK.2 a (mem_insert_of_mem haMem) i (mem_insert_self i A)
    rw [ha a haMem, if_neg hai] at hlo
    rw [ha' a haMem, if_neg hai] at hro
    rw [inner_sub_right, hlo, hro, sub_self]

/-- Accepting a row at a node with another possible row cuts the difference
space by at least one dimension. -/
theorem differenceSpace_dim_drop {P : ErasureProblem} {H K : BitSquare P.n}
    {A S : Finset (Fin P.n)} {i : Fin P.n}
    (hH : PartialCompletion P (insert i A) H) (hK : PartialCompletion P (insert i A) K)
    (hi : i ∉ A) (hs : P.rowHoles i ⊆ S) (ha : ∀ a ∈ A, K a = H a)
    (hne : H i ≠ K i) :
    Module.finrank ℝ (differenceSpace S (insert i A) H) <
      Module.finrank ℝ (differenceSpace S A H) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (differenceSpace_mono (subset_insert i A)) ?_
  intro heq
  let v := rowVector (H i) - rowVector (K i)
  have hv : v ∈ differenceSpace S A H :=
    row_sub_mem_differenceSpace hH hK hi hs (fun _ _ => rfl) ha
  have hz : ⟪rowVector (H i), v⟫_ℝ = 0 :=
    ((mem_differenceSpace.mp (heq ▸ hv)).2 i (mem_insert_self i A))
  have hne' : v ≠ 0 := by
    intro hzero
    apply hne
    have hrow : rowVector (H i) = rowVector (K i) := sub_eq_zero.mp hzero
    exact funext fun j => rowVector_eval_injective (H i) (K i) j (congrArg (fun x : RowSpace P.n => x j) hrow)
  have hpos := real_inner_self_pos.mpr hne'
  have hx : ⟪rowVector (H i), rowVector (H i)⟫_ℝ = (P.n : ℝ) := by
    simpa using hH.2 i (mem_insert_self i A) i (mem_insert_self i A)
  have hy : ⟪rowVector (K i), rowVector (K i)⟫_ℝ = (P.n : ℝ) := by
    simpa using hK.2 i (mem_insert_self i A) i (mem_insert_self i A)
  simp only [v, inner_sub_right, inner_sub_left] at hpos hz
  rw [real_inner_comm (rowVector (H i)) (rowVector (K i))] at hpos
  linarith

/-- Keep the accepted rows of a matrix, with a fixed value on the other rows. -/
def rowsAt {n : ℕ} (A : Finset (Fin n)) (H : BitSquare n) : BitSquare n :=
  fun i => if i ∈ A then H i else fun _ => false

theorem rowsAt_eq_iff {n : ℕ} {A : Finset (Fin n)} {H K : BitSquare n} :
    rowsAt A H = rowsAt A K ↔ ∀ i ∈ A, H i = K i := by
  constructor
  · intro h i hi
    simpa [rowsAt, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ A
    · simp [rowsAt, hi, h i hi]
    · simp [rowsAt, hi]

theorem card_image_le_mul_fibers {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (L : Finset α) (f : α → β) (g : α → γ) (M : ℕ)
    (h : ∀ x ∈ L.image f, ((L.filter fun z => f z = x).image g).card ≤ M) :
    (L.image g).card ≤ (L.image f).card * M := by
  have he : L.image g = (L.image f).biUnion fun x => (L.filter fun z => f z = x).image g := by
    ext y
    simp only [mem_image, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨f z, ⟨z, hz, rfl⟩, z, ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨_, _, z, ⟨hz, _⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [he]
  exact card_biUnion_le_card_mul _ _ _ h

/-- In one band there are at most 2^(m*k) extensions of the common accepted
rows, where k is the starting dimension and m is a cap on that dimension. -/
theorem band_extension_card_le {P : ErasureProblem} (S T A : Finset (Fin P.n))
    (L : Finset (BitSquare P.n)) (H : BitSquare P.n) (hH : H ∈ L)
    (hL : ∀ G ∈ L, PartialCompletion P (A ∪ T) G) (hA : ∀ G ∈ L, ∀ i ∈ A, G i = H i)
    (hdis : ∀ i ∈ T, i ∉ A) (hS : ∀ i ∈ T, P.rowHoles i ⊆ S)
    (m : ℕ) (hm : Module.finrank ℝ (differenceSpace S A H) ≤ m) :
    (L.image (rowsAt (A ∪ T))).card ≤ 2 ^ (m * Module.finrank ℝ (differenceSpace S A H)) := by
  induction T using Finset.induction_on generalizing A L H with
  | empty =>
    rw [union_empty]
    have h : (L.image (rowsAt A)).card ≤ 1 := by
      apply card_le_one.mpr
      rintro _ hx _ hy
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hy
      exact rowsAt_eq_iff.mpr (fun i hi => (hA X hX i hi).trans (hA Y hY i hi).symm)
    exact h.trans (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
  | @insert i T hi ih =>
    let choices := L.image (fun G => G i)
    let k := Module.finrank ℝ (differenceSpace S A H)
    have hiA := hdis i (mem_insert_self i T)
    have hiS := hS i (mem_insert_self i T)
    have hstep (G : BitSquare P.n) (hG : G ∈ L) : PartialCompletion P (insert i A) G :=
      (hL G hG).mono (by
        intro a ha
        rcases mem_insert.mp ha with he | ha
        · subst a
          exact mem_union_right A (mem_insert_self i T)
        · exact mem_union_left _ ha)
    have hchoices : choices.card ≤ 2 ^ k := by
      apply rowTrials_card_le
      intro x hx y hy
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hy
      exact row_sub_mem_differenceSpace (hstep X hX) (hstep Y hY) hiA hiS (hA X hX) (hA Y hY)
    let d := if 1 < choices.card then k - 1 else k
    have hper (x : Fin P.n → Bool) (hx : x ∈ choices) :
        ((L.filter fun G => G i = x).image (rowsAt (A ∪ insert i T))).card ≤ 2 ^ (m * d) := by
      obtain ⟨G, hG, hGx⟩ := mem_image.mp hx
      let F := L.filter (fun K => K i = x)
      have hf (K) (hK : K ∈ F) := (mem_filter.mp hK).1
      have hGF : G ∈ F := mem_filter.mpr ⟨hG, hGx⟩
      have he : differenceSpace S A G = differenceSpace S A H :=
        differenceSpace_congr (hA G hG)
      have hd : Module.finrank ℝ (differenceSpace S (insert i A) G) ≤ d := by
        unfold d
        split_ifs with hmany
        · have hy : ∃ y ∈ choices, y ≠ x := by
            by_contra! hall
            exact (not_le_of_gt hmany) (card_le_one.mpr fun a ha b hb => (hall a ha).trans (hall b hb).symm)
          obtain ⟨y, hy, hyx⟩ := hy
          obtain ⟨K, hK, hKy⟩ := mem_image.mp hy
          have hdiff : G i ≠ K i := by rw [hGx, hKy]; exact hyx.symm
          have hdrop := differenceSpace_dim_drop (hstep G hG) (hstep K hK) hiA hiS
            (fun a ha => (hA K hK a ha).trans (hA G hG a ha).symm) hdiff
          rw [he] at hdrop
          exact Nat.le_sub_one_of_lt hdrop
        · change _ ≤ Module.finrank ℝ (differenceSpace S A H)
          rw [← he]
          exact Submodule.finrank_mono (differenceSpace_mono (subset_insert i A))
      have hagree (K) (hK : K ∈ F) (a) (ha : a ∈ insert i A) : K a = G a := by
        rcases mem_insert.mp ha with rfl | ha
        · exact (mem_filter.mp hK).2.trans hGx.symm
        · exact (hA K (hf K hK) a ha).trans (hA G hG a ha).symm
      have hdis' (a) (ha : a ∈ T) : a ∉ insert i A := by
        simp only [mem_insert, not_or]
        exact ⟨fun h => hi (h ▸ ha), hdis a (mem_insert_of_mem ha)⟩
      have hset : A ∪ insert i T = insert i A ∪ T := by
        ext j
        simp only [mem_union, mem_insert]
        tauto
      change (F.image _).card ≤ _
      rw [hset]
      have hF (K) (hK : K ∈ F) : PartialCompletion P (insert i A ∪ T) K := by
        rw [← hset]
        exact hL K (hf K hK)
      refine (ih (insert i A) F G hGF hF hagree ?_ ?_ ?_).trans ?_
      · exact hdis'
      · exact fun a ha => hS a (mem_insert_of_mem ha)
      · have hdk : d ≤ k := by dsimp [d]; split <;> omega
        exact hd.trans (hdk.trans hm)
      · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd)
    have hmul := card_image_le_mul_fibers L (fun G => G i) (rowsAt (A ∪ insert i T))
      (2 ^ (m * d)) (fun x hx => hper x hx)
    refine hmul.trans ?_
    change choices.card * 2 ^ (m * d) ≤ 2 ^ (m * k)
    unfold d
    split_ifs with hmany
    · have hk : 0 < k := by
        by_contra! h
        have hk0 : k = 0 := by omega
        simp [hk0] at hchoices
        omega
      calc
        _ ≤ 2 ^ k * 2 ^ (m * (k - 1)) := Nat.mul_le_mul_right _ hchoices
        _ = 2 ^ (k + m * (k - 1)) := (pow_add ..).symm
        _ ≤ _ := by
          apply Nat.pow_le_pow_right (by decide)
          calc
            _ ≤ m + m * (k - 1) := Nat.add_le_add_right hm _
            _ = m * (1 + (k - 1)) := by ring
            _ = m * k := by rw [Nat.add_sub_of_le hk]
    · simpa using Nat.mul_le_mul_right (2 ^ (m * k)) (show choices.card ≤ 1 by omega)

end Nested

end

end ListRepair
