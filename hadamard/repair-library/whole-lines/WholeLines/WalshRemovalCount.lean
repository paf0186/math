import WholeLines.WalshRemovalPositions

/-! Count good draws by first specifying the lost set and its ordered planes. -/

open Finset Identification
open scoped BigOperators

noncomputable section

namespace WholeLines
open Classical

variable {a k l r : ℕ}

def removalRemainder (R : Finset (Labels k l)) (Q : Fin a → Finset (Labels k l)) :
    Finset (Labels k l) := R \ univ.biUnion Q

private theorem family_mem {R : Finset (Labels k l)} {Q : Fin a → Finset (Labels k l)}
    (h : removalFamily R Q) (i : Fin a) : Q i ∈ lostWalsh R := by
  rw [← h.2]
  exact mem_image_of_mem _ (mem_univ _)

theorem removalFamily_card_ge {R : Finset (Labels k l)} {Q : Fin a → Finset (Labels k l)}
    (hF : removalFamily R Q) : 4 * a ≤ R.card := by
  have hs : univ.biUnion Q ⊆ R := by
    intro q hq
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq
    exact (mem_lostWalsh.mp (family_mem hF i)).2 hi
  have hcard (i : Fin a) : (Q i).card = 4 :=
    (walsh_mem_closedSets.mp (mem_lostWalsh.mp (family_mem hF i)).1).1
  have hD : (↑(univ : Finset (Fin a)) : Set (Fin a)).PairwiseDisjoint Q :=
    fun _ _ _ _ hne => hF.1 hne
  have hc : (univ.biUnion Q).card = 4 * a := by
    rw [card_biUnion hD]
    simp [hcard, mul_comm]
  exact hc ▸ card_le_card hs

theorem removalRemainder_unique (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l))
    (hb : ¬ removalBad S d) :
    removalRemainder (removalUnion S d) (fun i => planeSupport (d i)) = S := by
  have hi : Function.Injective (removalValue S d) := by
    by_contra hn
    exact hb (Or.inl hn)
  have hs := ((removalValue_injective_iff S d).mp hi).2.2
  rw [removalRemainder, removalUnion_eq]
  ext q
  have hd (hq : q ∈ S) : q ∉ univ.biUnion (fun i => planeSupport (d i)) := by
    intro hq'
    obtain ⟨i, _, hqi⟩ := mem_biUnion.mp hq'
    exact disjoint_left.mp (hs i) hqi hq
  simp only [mem_sdiff, mem_union]
  exact ⟨fun ⟨hu, hn⟩ => hu.resolve_right hn, fun h => ⟨Or.inl h, hd h⟩⟩

theorem removalRemainder_good {R : Finset (Labels k l)} {Q : Fin a → Finset (Labels k l)}
    (hF : removalFamily R Q) {d : Fin a → PlaneData (Labels k l)}
    (hd : ∀ i, planeSupport (d i) = Q i) :
    ¬ removalBad (removalRemainder R Q) d ∧
      lostWalsh (removalRemainder R Q) = ∅ ∧
      removalUnion (removalRemainder R Q) d = R := by
  let S := removalRemainder R Q
  have hQ (i : Fin a) := mem_lostWalsh.mp (family_mem hF i)
  have hsub : univ.biUnion Q ⊆ R := by
    intro q hq
    obtain ⟨i, _, hqi⟩ := mem_biUnion.mp hq
    exact (hQ i).2 hqi
  have hdisj (i : Fin a) : Disjoint (Q i) S := by
    rw [disjoint_left]
    intro q hqi hqs
    exact (mem_sdiff.mp hqs).2 (mem_biUnion.mpr ⟨i, mem_univ _, hqi⟩)
  have hU : removalUnion S d = R := by
    rw [removalUnion_eq]
    simp only [hd]
    exact sdiff_union_of_subset hsub
  have hi : Function.Injective (removalValue S d) := by
    apply (removalValue_injective_iff S d).mpr
    refine ⟨fun i => planeGenuine_of_card (by rw [hd]; exact (walsh_mem_closedSets.mp (hQ i).1).1),
      ?_, ?_⟩
    · simpa only [hd] using hF.1
    · simpa only [hd] using hdisj
  refine ⟨?_, ?_, hU⟩
  · rintro (hn | ⟨T, hcard, _, hne, hsum⟩)
    · exact hn hi
    · let U := T.image (removalValue S d)
      have hU' : U ∈ lostWalsh R := by
        refine mem_lostWalsh.mpr ⟨walsh_mem_closedSets.mpr ⟨?_, ?_⟩, ?_⟩
        · change (T.image (removalValue S d)).card = 4
          rw [card_image_of_injective _ hi, hcard]
        · change ∑ q ∈ T.image (removalValue S d), q = 0
          rw [sum_image (fun _ _ _ _ he => hi he), hsum]
        · rw [← hU]
          exact image_subset_image (subset_univ _)
      rw [← hF.2] at hU'
      obtain ⟨i, _, he⟩ := mem_image.mp hU'
      apply hne i (image_injective hi ?_)
      rw [image_removalBlock, hd, he]
  · apply eq_empty_iff_forall_notMem.mpr
    intro U hU'
    obtain ⟨hclosed, hUS⟩ := mem_lostWalsh.mp hU'
    have he : U ∈ univ.image Q := by
      rw [hF.2]
      exact mem_lostWalsh.mpr ⟨hclosed, hUS.trans sdiff_subset⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (Q i).card by
      rw [(walsh_mem_closedSets.mp hclosed).1]; decide)
    exact disjoint_left.mp (hdisj i) hq (hUS hq)

theorem removal_encoding_card {R : Finset (Labels k l)} {Q : Fin a → Finset (Labels k l)}
    (hF : removalFamily R Q) :
    Fintype.card {d : Fin a → PlaneData (Labels k l) // ∀ i, planeSupport (d i) = Q i} = 24 ^ a := by
  let e : {d : Fin a → PlaneData (Labels k l) // ∀ i, planeSupport (d i) = Q i} ≃
      (∀ i, {p : PlaneData (Labels k l) // planeSupport p = Q i}) :=
    { toFun := fun d i => ⟨d.val i, d.property i⟩
      invFun := fun d => ⟨fun i => (d i).val, fun i => (d i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  have hc (i : Fin a) :
      Fintype.card {p : PlaneData (Labels k l) // planeSupport p = Q i} = 24 :=
    let h := walsh_mem_closedSets.mp (mem_lostWalsh.mp (family_mem hF i)).1
    plane_encoding_card _ h.1 h.2
  simp_rw [hc]
  simp

private abbrev DrawPair (k l a : ℕ) := Finset (Labels k l) × (Fin a → PlaneData (Labels k l))
private abbrev FamilyPair (k l a : ℕ) := Finset (Labels k l) × (Fin a → Finset (Labels k l))

private def goodPairs (k l a r : ℕ) : Finset (DrawPair k l a) :=
  ((univ.powersetCard (r - 4 * a)) ×ˢ univ).filter
    fun x => ¬ removalBad x.1 x.2 ∧ lostWalsh x.1 = ∅

private def familyPairs (k l a r : ℕ) : Finset (FamilyPair k l a) :=
  ((univ.powersetCard r) ×ˢ univ).filter fun y => removalFamily y.1 y.2

private def orderedOutput (x : DrawPair k l a) : FamilyPair k l a :=
  (removalUnion x.1 x.2, fun i => planeSupport (x.2 i))

private theorem orderedOutput_mem (hr : 4 * a ≤ r)
    (x : DrawPair k l a) (hx : x ∈ goodPairs k l a r) :
    orderedOutput x ∈ familyPairs k l a r := by
  obtain ⟨hm, hb, hs⟩ := mem_filter.mp hx
  have hcard : x.1.card = r - 4 * a := (mem_powersetCard.mp (mem_product.mp hm).1).2
  have hi : Function.Injective (removalValue x.1 x.2) := by
    by_contra hn
    exact hb (Or.inl hn)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
    mem_univ _⟩, removalFamily_of_good _ _ hb hs⟩
  change (removalUnion x.1 x.2).card = r
  rw [removalUnion_card _ _ hi, hcard]
  omega

private theorem orderedOutput_fiber_card (y : FamilyPair k l a)
    (hy : y ∈ familyPairs k l a r) :
    ((goodPairs k l a r).filter fun x => orderedOutput x = y).card = 24 ^ a := by
  let F := (goodPairs k l a r).filter fun x => orderedOutput x = y
  have hF : removalFamily y.1 y.2 := (mem_filter.mp hy).2
  have hcard : y.1.card = r :=
    (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hy).1).1).2
  let e : F ≃ {d : Fin a → PlaneData (Labels k l) // ∀ i, planeSupport (d i) = y.2 i} :=
    { toFun := fun x => ⟨x.val.2, fun i =>
        congrFun (congrArg Prod.snd (mem_filter.mp x.property).2) i⟩
      invFun := fun d => ⟨(removalRemainder y.1 y.2, d.val), by
        obtain ⟨hb, hs, hu⟩ := removalRemainder_good hF d.property
        have hi : Function.Injective (removalValue (removalRemainder y.1 y.2) d.val) := by
          by_contra hn
          exact hb (Or.inl hn)
        have hc := removalUnion_card _ _ hi
        rw [hu, hcard] at hc
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _, by
            change (removalRemainder y.1 y.2).card = r - 4 * a
            omega⟩, mem_univ _⟩, hb, hs⟩, ?_⟩
        exact Prod.ext hu (funext d.property)⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · have hb : ¬ removalBad x.val.1 x.val.2 :=
            (mem_filter.mp (mem_filter.mp x.property).1).2.1
          have he : orderedOutput x.val = y := (mem_filter.mp x.property).2
          change removalRemainder y.1 y.2 = x.val.1
          rw [← he]
          exact removalRemainder_unique _ _ hb
        · rfl
      right_inv := fun d => Subtype.ext rfl }
  rw [← Fintype.card_coe F, Fintype.card_congr e, removal_encoding_card hF]

/-- The factor for the ordered supports is 24 to the power a, with the
remainder determined by deleting those supports from the lost set. -/
theorem removal_weighted_count (hr : 4 * a ≤ r)
    (w : Finset (Labels k l) → (Fin a → Finset (Labels k l)) → ℝ) :
    (∑ S ∈ (univ : Finset (Labels k l)).powersetCard (r - 4 * a),
      ∑ d : Fin a → PlaneData (Labels k l),
        if ¬ removalBad S d ∧ lostWalsh S = ∅ then
          w (removalUnion S d) (fun i => planeSupport (d i))
        else 0) =
    (24 : ℝ) ^ a * (∑ R ∈ (univ : Finset (Labels k l)).powersetCard r,
      ∑ Q : Fin a → Finset (Labels k l), if removalFamily R Q then w R Q else 0) := by
  classical
  let f (y : FamilyPair k l a) := w y.1 y.2
  have h1 :
      (∑ x ∈ goodPairs k l a r, f (orderedOutput x)) =
        ∑ S ∈ (univ : Finset (Labels k l)).powersetCard (r - 4 * a),
          ∑ d : Fin a → PlaneData (Labels k l),
            if ¬ removalBad S d ∧ lostWalsh S = ∅ then
              w (removalUnion S d) (fun i => planeSupport (d i)) else 0 := by
    rw [goodPairs, sum_filter, sum_product]
    rfl
  have h2 :
      (∑ y ∈ familyPairs k l a r, f y) =
        ∑ R ∈ (univ : Finset (Labels k l)).powersetCard r,
          ∑ Q : Fin a → Finset (Labels k l), if removalFamily R Q then w R Q else 0 := by
    rw [familyPairs, sum_filter, sum_product]
  rw [← h1, ← h2, ← sum_fiberwise_of_maps_to' (orderedOutput_mem hr) f, mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [sum_const, nsmul_eq_mul, orderedOutput_fiber_card y hy]
  norm_cast

end WholeLines
