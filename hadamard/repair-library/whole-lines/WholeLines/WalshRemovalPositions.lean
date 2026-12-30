import WholeLines.WalshRemovalGeometry

/-! Positions of the old labels and the inserted plane slots. -/

open Finset Identification
open scoped BigOperators

noncomputable section

namespace WholeLines
open Classical

variable {a k l : ℕ}

abbrev InsertedSlot (a : ℕ) := Fin a × PlaneCoeff
abbrev RemovalPosition {V : Type*} (a : ℕ) (S : Finset V) := InsertedSlot a ⊕ S

def removalValue (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l)) :
    RemovalPosition a S → Labels k l
  | .inl (i, z) => planeSlots (d i) z
  | .inr s => s.val

def removalBlock (S : Finset (Labels k l)) (i : Fin a) :
    Finset (RemovalPosition a S) :=
  univ.map ⟨fun z => Sum.inl (i, z), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

@[simp] theorem mem_removalBlock {S : Finset (Labels k l)} {i : Fin a}
    {p : RemovalPosition a S} : p ∈ removalBlock S i ↔ ∃ z, Sum.inl (i, z) = p := by
  rw [removalBlock, mem_map]
  exact ⟨fun ⟨z, _, hz⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨z, mem_univ _, hz⟩⟩

@[simp] theorem removalBlock_card (S : Finset (Labels k l)) (i : Fin a) :
    (removalBlock S i).card = 4 := by
  simp [removalBlock, PlaneCoeff, ZMod.card]

@[simp] theorem image_removalBlock (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l))
    (i : Fin a) : (removalBlock S i).image (removalValue S d) = planeSupport (d i) := by
  ext q
  simp only [mem_image, mem_removalBlock, planeSupport, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, h⟩
    exact ⟨z, h⟩
  · rintro ⟨z, h⟩
    exact ⟨.inl (i, z), ⟨z, rfl⟩, h⟩

/-- Inserted slots have distinct labels, avoiding S, precisely when this evaluation is injective. -/
theorem removalValue_injective_iff (S : Finset (Labels k l))
    (d : Fin a → PlaneData (Labels k l)) :
    Function.Injective (removalValue S d) ↔
      (∀ i, planeGenuine (d i)) ∧
      Pairwise (fun i j => Disjoint (planeSupport (d i)) (planeSupport (d j))) ∧
      (∀ i, Disjoint (planeSupport (d i)) S) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i u v huv
      exact (Prod.mk.inj (Sum.inl.inj (h (a₁ := .inl (i, u)) (a₂ := .inl (i, v)) huv))).2
    · intro i j hij
      rw [disjoint_left]
      intro q hqi hqj
      obtain ⟨u, _, rfl⟩ := mem_image.mp hqi
      obtain ⟨v, _, hv⟩ := mem_image.mp hqj
      exact hij (Prod.mk.inj (Sum.inl.inj (h (a₁ := .inl (i, u)) (a₂ := .inl (j, v)) hv.symm))).1
    · intro i
      rw [disjoint_left]
      intro q hqi hqs
      obtain ⟨u, _, rfl⟩ := mem_image.mp hqi
      exact Sum.inl_ne_inr (h (a₁ := .inl (i, u)) (a₂ := .inr ⟨_, hqs⟩) rfl)
  · rintro ⟨hg, hd, hs⟩ (⟨i, u⟩ | s) (⟨j, v⟩ | t) h
    · by_cases hij : i = j
      · subst j
        rw [show u = v from hg i h]
      · change planeSlots (d i) u = planeSlots (d j) v at h
        have hv : planeSlots (d i) u ∈ planeSupport (d j) := by
          rw [h]
          exact mem_image_of_mem _ (mem_univ v)
        exact False.elim (disjoint_left.mp (hd hij)
          (mem_image_of_mem _ (mem_univ u)) hv)
    · change planeSlots (d i) u = t.val at h
      exact False.elim (disjoint_left.mp (hs i)
        (mem_image_of_mem _ (mem_univ u)) (h.symm ▸ t.property))
    · change s.val = planeSlots (d j) v at h
      exact False.elim (disjoint_left.mp (hs j)
        (mem_image_of_mem _ (mem_univ v)) (h ▸ s.property))
    · exact congrArg Sum.inr (Subtype.ext h)

/-- The set of labels exposed after insertion, including the remainder. -/
def removalUnion (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l)) :
    Finset (Labels k l) := univ.image (removalValue S d)

theorem removalUnion_eq (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l)) :
    removalUnion S d = S ∪ univ.biUnion (fun i => planeSupport (d i)) := by
  ext q
  simp only [removalUnion, mem_image, mem_univ, true_and, mem_union, mem_biUnion, planeSupport]
  constructor
  · rintro ⟨⟨i, z⟩ | s, h⟩
    · exact Or.inr ⟨i, ⟨z, h⟩⟩
    · exact Or.inl (h ▸ s.property)
  · rintro (hs | ⟨i, z, h⟩)
    · exact ⟨.inr ⟨q, hs⟩, rfl⟩
    · exact ⟨.inl (i, z), h⟩

theorem removalUnion_card (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l))
    (hd : Function.Injective (removalValue S d)) :
    (removalUnion S d).card = S.card + 4 * a := by
  rw [removalUnion, card_image_of_injective _ hd]
  simp [PlaneCoeff, ZMod.card, add_comm, mul_comm]

def lostWalsh (R : Finset (Labels k l)) : Finset (Finset (Labels k l)) :=
  (closedSets (walsh k l)).filter (· ⊆ R)

@[simp] theorem mem_lostWalsh {R Q : Finset (Labels k l)} :
    Q ∈ lostWalsh R ↔ Q ∈ closedSets (walsh k l) ∧ Q ⊆ R :=
  mem_filter

/-- A collision or an unprescribed closed quadruple meeting an inserted position. -/
def removalBad (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l)) : Prop :=
  ¬ Function.Injective (removalValue S d) ∨
    ∃ T : Finset (RemovalPosition a S), T.card = 4 ∧
      (∃ p : InsertedSlot a, Sum.inl p ∈ T) ∧ (∀ i, T ≠ removalBlock S i) ∧
      ∑ p ∈ T, removalValue S d p = 0

theorem removalBad_free_genuine {S : Finset (Labels k l)}
    {d : Fin a → PlaneData (Labels k l)} (hb : ¬ removalBad S d) (i : Fin a) :
    planeGenuine (d i) := by
  have hi : Function.Injective (removalValue S d) := by
    by_contra hn
    exact hb (Or.inl hn)
  exact ((removalValue_injective_iff S d).mp hi).1 i

/-- The only closed sets under a good draw are those already in S and its inserted supports. -/
theorem closedSets_union_iff (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l))
    (hb : ¬ removalBad S d) (Q : Finset (Labels k l)) :
    Q ∈ lostWalsh (removalUnion S d) ↔
      Q ∈ lostWalsh S ∨ ∃ i, Q = planeSupport (d i) := by
  have hi : Function.Injective (removalValue S d) := by
    by_contra hn
    exact hb (Or.inl hn)
  constructor
  · intro hQ
    obtain ⟨hclosed, hsub⟩ := mem_lostWalsh.mp hQ
    by_cases hs : Q ⊆ S
    · exact Or.inl (mem_lostWalsh.mpr ⟨hclosed, hs⟩)
    right
    by_contra hx
    let T := univ.filter (fun p => removalValue S d p ∈ Q)
    have him : T.image (removalValue S d) = Q := by
      ext q
      constructor
      · rintro h
        obtain ⟨p, hp, rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hp).2
      · intro h
        obtain ⟨p, _, rfl⟩ := mem_image.mp (hsub h)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨hcard, hsum⟩ := walsh_mem_closedSets.mp hclosed
    apply hb (Or.inr ⟨T, ?_, ?_, ?_, ?_⟩)
    · rw [← him, card_image_of_injective _ hi] at hcard
      exact hcard
    · obtain ⟨q, hq, hqs⟩ := not_subset.mp hs
      obtain ⟨p, hp, hpq⟩ := mem_image.mp (him.symm ▸ hq)
      cases p with
      | inl p => exact ⟨p, hp⟩
      | inr s => exact False.elim (hqs (hpq ▸ s.property))
    · intro i he
      exact hx ⟨i, by rw [← him, he, image_removalBlock]⟩
    · rw [← him, sum_image (fun _ _ _ _ he => hi he)] at hsum
      exact hsum
  · rintro (hS | ⟨i, rfl⟩)
    · obtain ⟨hc, hs⟩ := mem_lostWalsh.mp hS
      exact mem_lostWalsh.mpr ⟨hc, hs.trans (by rw [removalUnion_eq]; exact subset_union_left)⟩
    · have hg := ((removalValue_injective_iff S d).mp hi).1 i
      refine mem_lostWalsh.mpr ⟨walsh_mem_closedSets.mpr
        ⟨planeSupport_card _ hg, planeSupport_sum _ hg⟩, ?_⟩
      rw [removalUnion_eq]
      exact (subset_biUnion_of_mem (fun i => planeSupport (d i)) (mem_univ i)).trans subset_union_right

/-- The order of the supports is retained, and every lost closed set appears. -/
def removalFamily (R : Finset (Labels k l)) (Q : Fin a → Finset (Labels k l)) : Prop :=
  Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧ univ.image Q = lostWalsh R

theorem removalFamily_of_good (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l))
    (hb : ¬ removalBad S d) (hs : lostWalsh S = ∅) :
    removalFamily (removalUnion S d) (fun i => planeSupport (d i)) := by
  have hi : Function.Injective (removalValue S d) := by
    by_contra hn
    exact hb (Or.inl hn)
  refine ⟨((removalValue_injective_iff S d).mp hi).2.1, ?_⟩
  ext Q
  rw [closedSets_union_iff S d hb, hs]
  simp [eq_comm]

end WholeLines
