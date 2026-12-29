module

public import Switch.Maximum

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
structure Min (H Y : MatC n) (w : ℕ) : Prop where
  h : W H w
  g : W Y w
  eq : distance H Y = w

theorem Min.symm (m : Min H Y w) : Min Y H w :=
  ⟨m.g,m.h,(distance_swap H Y).trans m.eq⟩
theorem Min.tr (m : Min H Y w) : Min Hᵀ Yᵀ w :=
  ⟨m.h.tr,m.g.tr,(distance_tr H Y).trans m.eq⟩

theorem Min.flat (m : Min H Y w) (hi : i ∈ active H Y) (hj : j ∈ active H Y)
    (hk : k ∈ active H Y) (hp : p ∈ changes H Y i) (hq : q ∈ changes H Y i) :
    H j p * H k q = H j q * H k p := by
  obtain ⟨c,nc,u⟩ := strip m.h m.g m.eq hi hj
  obtain ⟨d,_,v⟩ := strip m.h m.g m.eq hi hk
  apply mul_left_cancel₀ nc
  rw [← mul_assoc,← mul_assoc,← (u p hp).2,← (u q hq).2,(v p hp).2,(v q hq).2]
  ring

theorem Min.ratio (m : Min H Y w) (hi : i ∈ active H Y) (hj : j ∈ active H Y)
    (hp : p ∈ changes H Y i) (hq : q ∈ changes H Y i) :
    Y j p * H j q = Y j q * H j p := by
  obtain ⟨c,nc,u⟩ := strip m.h m.g m.eq hi hj
  obtain ⟨d,nd,v⟩ := strip m.g m.h m.symm.eq
    (by rwa [act_swap] : i ∈ active Y H) (by rwa [act_swap] : j ∈ active Y H)
  rw [change_swap] at v
  have e (r) (hr : r ∈ changes H Y i) : d * Y j r = -(c * H j r) := by
    rw [← (u r hr).2,← (v r hr).2,delta,delta,neg_sub]
  apply mul_left_cancel₀ nd
  rw [← mul_assoc,← mul_assoc,e p hp,e q hq]
  ring

theorem Min.cover (m : Min H Y w) (hp : p ∈ changes H Y i) (hp' : p ∈ changes H Y j) :
    changes H Y i ⊆ changes H Y j := by
  intro q hq
  rw [change]
  intro eq
  have b := m.ratio (moved hp) (moved hp') hp hq
  rw [← eq,mul_comm (H j q)] at b
  obtain ⟨_,_,u⟩ := strip m.h m.g m.eq (moved hp) (moved hp')
  exact change.mp hp' (mul_right_cancel₀ (u q hq).1.ne b.symm)

theorem Min.equal (m : Min H Y w) (hp : p ∈ changes H Y i) (hp' : p ∈ changes H Y j) :
    changes H Y i = changes H Y j := Subset.antisymm (m.cover hp hp') (m.cover hp' hp)

structure Groups (n l : ℕ) where
  sets : Fin l → Finset (Fin n)
  size : ℕ
  pos : 0 < size
  card : ∀ t, (sets t).card = size
  uniq : ∀ {t u i}, i ∈ sets t → i ∈ sets u → t = u

variable {l : ℕ} {R C : Groups n l} {t u : Fin l}
def Groups.all (R : Groups n l) := univ.biUnion R.sets
theorem Groups.nonempty (R : Groups n l) (t) : (R.sets t).Nonempty :=
  card_pos.mp (by rw [R.card]; exact R.pos)
theorem Groups.mem (a : i ∈ R.sets t) : i ∈ R.all :=
  mem_biUnion.mpr ⟨t,mem_univ _,a⟩
theorem Groups.disj (R : Groups n l) : Set.PairwiseDisjoint (↑(univ : Finset (Fin l))) R.sets :=
  fun _ _ _ _ ne => disjoint_left.mpr fun _ a b => ne (R.uniq a b)
theorem Groups.total (R : Groups n l) : R.all.card = l * R.size := by
  rw [Groups.all,card_biUnion R.disj]
  simp [R.card]

structure Layout (H Y : MatC n) (R C : Groups n l) : Prop where
  row : ∀ {t i}, i ∈ R.sets t → changes H Y i = C.sets t
  col : ∀ {t p}, p ∈ C.sets t → changes Hᵀ Yᵀ p = R.sets t
  allRows : R.all = active H Y
  allCols : C.all = active Hᵀ Yᵀ

theorem Layout.tr (b : Layout H Y R C) : Layout Hᵀ Yᵀ C R :=
  ⟨b.col,fun {_ _} hp => by simpa using b.row hp,b.allCols,by simpa using b.allRows⟩
theorem Layout.weight (m : Min H Y w) (b : Layout H Y R C) (hl : 0 < l) :
    l * R.size * C.size = w := by
  let t : Fin l := ⟨0,hl⟩
  obtain ⟨i,hi⟩ := R.nonempty t
  rw [← R.total,b.allRows,← C.card t,← b.row hi]
  exact exact_count m.h m.g m.eq (by rw [← b.allRows]; exact Groups.mem hi)

theorem make_groups (S : Fin l → Finset (Fin n)) (hl : 0 < l)
    (nonempty : ∀ t, (S t).Nonempty) (uniq : ∀ {t u i}, i ∈ S t → i ∈ S u → t = u)
    (size : ∀ t u, (S t).card = (S u).card) : ∃ R : Groups n l, R.sets = S := by
  let t : Fin l := ⟨0,hl⟩
  exact ⟨⟨S,(S t).card,card_pos.mpr (nonempty t),fun u => size u t,uniq⟩,rfl⟩
end

end Switch.Weighing
