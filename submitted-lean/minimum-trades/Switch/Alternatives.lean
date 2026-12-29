module

public import Switch.Uniqueness

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


variable {Z : MatC n}

def Completes (H : MatC n) (w : ℕ) (R C : Groups n l) (Z : MatC n) : Prop :=
  W Z w ∧ ∀ i p, ¬ At R C i p → Z i p = H i p

theorem other_layout (m : Min H Y w) (b : Layout H Y R C)
    (v : Completes H w R C Z) (ne : H ≠ Z) : Min H Z w ∧ Layout H Z R C := by
  have inc (i) : changes H Z i ⊆ changes H Y i := by
    intro p hp
    exact change.mpr (b.at_iff.mp (by
      by_contra bad
      exact change.mp hp (v.2 i p bad).symm))
  have bound := sum_le_sum (s := univ) fun i _ => card_le_card (inc i)
  have eq : distance H Z = distance H Y :=
    le_antisymm bound (m.eq.trans_le (lower m.h v.1 ne))
  have row (i) : changes H Z i = changes H Y i := eq_of_subset_of_card_le (inc i)
    ((sum_eq_sum_iff_of_le (s := univ) (fun k _ => card_le_card (inc k))).mp eq i (mem_univ i)).ge
  have col (p) : changes Hᵀ Zᵀ p = changes Hᵀ Yᵀ p := by
    ext i
    simpa using (show p ∈ changes H Z i ↔ p ∈ changes H Y i by rw [row])
  refine ⟨⟨m.h,v.1,eq.trans m.eq⟩,?_,?_,?_,?_⟩
  · intro t i hi; rw [row,b.row hi]
  · intro t p hp; rw [col,b.col hp]
  · rw [b.allRows]; ext; simp [row]
  · rw [b.allCols]; ext; simp [col]

theorem Paint.unique (a : Paint H Y R C z) (b : Paint H Z R C z) : Y = Z := by
  ext i p
  by_cases e : At R C i p
  · obtain ⟨_,hi,hp⟩ := e
    rw [a.inside hi hp,b.inside hi hp]
  · rw [a.outside e,b.outside e]

theorem paint_exists (H : MatC n) (R C : Groups n l) (z : Fin l → ℂ) :
    ∃ Y, Paint H Y R C z := by
  let Y : MatC n := Matrix.of fun i p =>
    if e : At R C i p then z e.choose * H i p else H i p
  refine ⟨Y,?_,?_⟩
  · intro t i p hi hp
    have e : At R C i p := ⟨t,hi,hp⟩
    simp [Y,e,R.uniq e.choose_spec.1 hi]
  · intro i p e; simp [Y,e]

theorem phase_description (m : Min H Y w) (b : Layout H Y R C)
    (hl : 0 < l) (u : Blocks H R C r c B) (d : ∀ t, B t t = 1) :
    Completes H w R C Z ↔ ∃ z, (∀ t, U (z t)) ∧ Phase B z ∧ Paint H Z R C z := by
  have weight := b.weight m hl
  constructor
  · intro v
    by_cases ne : H = Z
    · subst Z
      exact ⟨fun _ => 1,fun _ => U.one,fun _ _ _ => by simp,
        fun {_ _ _} _ _ => (one_mul _).symm,fun {_ _} _ => rfl⟩
    obtain ⟨m',b'⟩ := other_layout m b v ne
    obtain ⟨z,a,f⟩ := paint m' b'
    exact ⟨z,fun t => (a t).1,phase_of_min m' u f d (fun t => (a t).1) hl weight,f⟩
  · rintro ⟨z,a,ph,f⟩
    exact ⟨f.weighing u m.h weight d a ph,fun _ _ e => f.outside e⟩

theorem exactly_two (m : Min H Y w) (b : Layout H Y R C) (big : 3 ≤ l) :
    H ≠ Y ∧ ∀ Z, Completes H w R C Z ↔ Z = H ∨ Z = Y := by
  have hl : 0 < l := by omega
  have weight := b.weight m hl
  obtain ⟨r,c,B,u,d⟩ := normalize m b
  obtain ⟨z,a,f⟩ := paint m b
  have ph := phase_of_min m u f d (fun t => (a t).1) hl weight
  refine ⟨?_,fun Z => ⟨fun v => ?_,?_⟩⟩
  · intro eq
    have e := m.eq
    rw [← eq] at e
    simp [distance,changes] at e
    exact m.h.pos.ne e
  · by_cases ne : H = Z
    · exact .inl ne.symm
    obtain ⟨m',b'⟩ := other_layout m b v ne
    obtain ⟨y,a',f'⟩ := paint m' b'
    have ph' := phase_of_min m' u f' d (fun t => (a' t).1) hl weight
    have eq := phase_unique u.entry big ph ph' a a'
    subst y
    exact .inr (f'.unique f)
  · rintro (rfl|rfl)
    · exact ⟨m.h,fun _ _ _ => rfl⟩
    · exact ⟨m.g,fun _ _ v => f.outside v⟩
end

end Switch.Weighing
