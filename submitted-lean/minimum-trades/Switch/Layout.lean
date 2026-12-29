module

public import Switch.Groups

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
theorem Min.same_size (m : Min H Y w) (hi : i ∈ active H Y) (hj : j ∈ active H Y) :
    (changes H Y i).card = (changes H Y j).card :=
  Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨_,hi⟩)
    ((exact_count m.h m.g m.eq hi).trans (exact_count m.h m.g m.eq hj).symm)

theorem Min.layout (m : Min H Y w) :
    ∃ l, 0 < l ∧ ∃ R C : Groups n l, Layout H Y R C := by
  let E := (active H Y).image (changes H Y)
  have nz : (active H Y).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro e
    have t := distance_active H Y
    rw [e,sum_empty,m.eq] at t
    exact m.h.pos.ne t
  have hl : 0 < E.card := card_pos.mpr (nz.image _)
  let f : Fin E.card ≃ ↥E := E.equivFin.symm
  let B := fun t => (f t).val
  have orig (t) : ∃ i ∈ active H Y, changes H Y i = B t := mem_image.mp (f t).property
  have onto (i) (hi : i ∈ active H Y) : ∃ t, B t = changes H Y i :=
    ⟨f.symm ⟨_,mem_image_of_mem (changes H Y) hi⟩,by simp [B]⟩
  have non (t) : (B t).Nonempty := by
    obtain ⟨i,hi,e⟩ := orig t
    rw [← e]; exact act.mp hi
  have uniq {t u p} (ht : p ∈ B t) (hu : p ∈ B u) : t = u := by
    obtain ⟨i,_,ei⟩ := orig t
    obtain ⟨j,_,ej⟩ := orig u
    apply f.injective
    apply Subtype.ext
    change B t = B u
    rw [← ei,← ej]
    exact m.equal (by rwa [ei]) (by rwa [ej])
  obtain ⟨C,ec⟩ := make_groups B hl non uniq (by
    intro t u
    obtain ⟨i,hi,ei⟩ := orig t
    obtain ⟨j,hj,ej⟩ := orig u
    rw [← ei,← ej]
    exact m.same_size hi hj)
  choose p hp using non
  let A := fun t => changes Hᵀ Yᵀ (p t)
  have ar (t) : p t ∈ active Hᵀ Yᵀ := by
    obtain ⟨i,_,ei⟩ := orig t
    exact act.mpr ⟨i,by simpa using (show p t ∈ changes H Y i by rw [ei]; exact hp t)⟩
  have row {t i} (hi : i ∈ A t) : changes H Y i = B t := by
    obtain ⟨j,_,ej⟩ := orig t
    rw [← ej]
    exact m.equal (by simpa [A] using hi : p t ∈ changes H Y i) (by rw [ej]; exact hp t)
  obtain ⟨R,er⟩ := make_groups A hl (fun t => act.mp (ar t)) (by
    intro t u i hi hj
    exact f.injective (Subtype.ext ((row hi).symm.trans (row hj))))
    (fun t u => m.tr.same_size (ar t) (ar u))
  have col {t q} (hq : q ∈ B t) : changes Hᵀ Yᵀ q = A t := by
    obtain ⟨i,_,ei⟩ := orig t
    exact m.tr.equal (by simpa using (show q ∈ changes H Y i by rwa [ei]) :
      i ∈ changes Hᵀ Yᵀ q) (by simpa using (show p t ∈ changes H Y i by rw [ei]; exact hp t))
  refine ⟨E.card,hl,R,C,?_,?_,?_,?_⟩
  · intro t i hi
    rw [er] at hi
    rw [ec]; exact row hi
  · intro t q hq
    rw [ec] at hq
    rw [er]; exact col hq
  · ext i
    rw [Groups.all,er,mem_biUnion]
    constructor
    · rintro ⟨t,_,hi⟩
      rw [act,row hi]; exact ⟨p t,hp t⟩
    · intro hi
      obtain ⟨t,e⟩ := onto i hi
      exact ⟨t,mem_univ _,by simpa [A] using (show p t ∈ changes H Y i by rw [← e]; exact hp t)⟩
  · ext q
    rw [Groups.all,ec,mem_biUnion]
    constructor
    · rintro ⟨t,_,hq⟩
      rw [act,col hq]; exact act.mp (ar t)
    · intro hq
      obtain ⟨i,hi⟩ := act.mp hq
      have hi' : q ∈ changes H Y i := by simpa using hi
      obtain ⟨t,e⟩ := onto i (moved hi')
      exact ⟨t,mem_univ _,by rwa [e]⟩
end

end Switch.Weighing
