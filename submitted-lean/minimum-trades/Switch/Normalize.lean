module

public import Switch.Blocks

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


theorem Layout.activeRow (b : Layout H Y R C) (hi : i ∈ R.sets t) :
    i ∈ active H Y := by rw [← b.allRows]; exact Groups.mem hi

theorem Layout.activeCol (b : Layout H Y R C) (hp : p ∈ C.sets t) :
    p ∈ active Hᵀ Yᵀ := by rw [← b.allCols]; exact Groups.mem hp

theorem Layout.unit (b : Layout H Y R C) (m : Min H Y w) (hi : i ∈ R.sets t)
    (hp : p ∈ C.sets u) : U (H i p) := by
  obtain ⟨j,hj⟩ := R.nonempty u
  obtain ⟨_,_,f⟩ := strip m.h m.g m.eq (b.activeRow hj) (b.activeRow hi)
  exact (f p (by rwa [b.row hj])).1

theorem Layout.symm (b : Layout H Y R C) : Layout Y H R C where
  row := fun {_ _} hi => by rw [change_swap,b.row hi]
  col := fun {_ _} hp => by rw [change_swap,b.col hp]
  allRows := by rw [act_swap,b.allRows]
  allCols := by rw [act_swap,b.allCols]

theorem normalize (m : Min H Y w) (b : Layout H Y R C) :
    ∃ r c B, Blocks H R C r c B ∧ ∀ t, B t t = 1 := by
  choose I hI using R.nonempty
  choose P hP using C.nonempty
  let d := fun t => H (I t) (P t)
  have ud (t) : U (d t) := b.unit m (hI t) (hP t)
  let r := fun t i => H i (P t)
  let c := fun t p => H (I t) p * conj (d t)
  let B : MatC l := Matrix.of fun t u => H (I t) (P u) * conj (d t)
  refine ⟨r,c,B,⟨fun {t i} hi => b.unit m hi (hP t),
    fun {u p} hp => (b.unit m (hI u) hp).mul (ud u).bar,
    fun t u => (b.unit m (hI t) (hP u)).mul (ud t).bar,?_⟩,ud⟩
  intro t u i p hi hp
  have a : H i p * d t = H (I t) p * H i (P t) :=
    m.tr.flat (b.activeCol (hP t)) (b.activeCol hp) (b.activeCol (hP t))
      (by rwa [b.col (hP t)]) (by rw [b.col (hP t)]; exact hI t)
  have e : H (I t) p * d u = H (I t) (P u) * H (I u) p :=
    m.flat (b.activeRow (hI u)) (b.activeRow (hI t)) (b.activeRow (hI u))
      (by rwa [b.row (hI u)]) (by rw [b.row (hI u)]; exact hP u)
  rw [(ud t).div a,(ud u).div e]
  simp only [B,of_apply,r,c]
  ring

def At (R C : Groups n l) (i p : Fin n) := ∃ t, i ∈ R.sets t ∧ p ∈ C.sets t

structure Paint (H Y : MatC n) (R C : Groups n l) (z : Fin l → ℂ) : Prop where
  inside : ∀ {t i p}, i ∈ R.sets t → p ∈ C.sets t → Y i p = z t * H i p
  outside : ∀ {i p}, ¬ At R C i p → Y i p = H i p

theorem Layout.at_iff (b : Layout H Y R C) : At R C i p ↔ H i p ≠ Y i p := by
  rw [← change]
  constructor
  · rintro ⟨t,hi,hp⟩
    rwa [b.row hi]
  · intro hp
    have hi := moved hp
    rw [← b.allRows,Groups.all,mem_biUnion] at hi
    obtain ⟨t,_,hi⟩ := hi
    exact ⟨t,hi,by rwa [← b.row hi]⟩

theorem paint (m : Min H Y w) (b : Layout H Y R C) :
    ∃ z, (∀ t, U (z t) ∧ z t ≠ 1) ∧ Paint H Y R C z := by
  choose I hI using R.nonempty
  choose P hP using C.nonempty
  let z := fun t => Y (I t) (P t) * conj (H (I t) (P t))
  have inside {t i p} (hi : i ∈ R.sets t) (hp : p ∈ C.sets t) :
      Y i p = z t * H i p := by
    have a : Y i p * H i (P t) = Y i (P t) * H i p :=
      m.ratio (b.activeRow hi) (b.activeRow hi)
        (by rwa [b.row hi]) (by rw [b.row hi]; exact hP t)
    have e : Y i (P t) * H (I t) (P t) = Y (I t) (P t) * H i (P t) :=
      m.tr.ratio (b.activeCol (hP t)) (b.activeCol (hP t))
        (by rwa [b.col (hP t)]) (by rw [b.col (hP t)]; exact hI t)
    apply mul_right_cancel₀ (b.unit m hi (hP t)).ne
    rw [a,(b.unit m (hI t) (hP t)).div e]
    unfold z
    ring
  refine ⟨z,fun t => ⟨(b.symm.unit m.symm (hI t) (hP t)).mul (b.unit m (hI t) (hP t)).bar,
    fun e => ?_⟩,inside,fun {_ _} a => Eq.symm (not_ne_iff.mp (mt b.at_iff.mpr a))⟩
  have eq := inside (hI t) (hP t)
  rw [e,one_mul] at eq
  exact b.at_iff.mp ⟨t,hI t,hP t⟩ eq.symm
end

end Switch.Weighing
