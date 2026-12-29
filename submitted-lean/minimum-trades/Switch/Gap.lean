module

public import Switch.Pairs

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y : Mat n} {i j p q u v : Fin n} {k l : ℕ}

theorem exceptional_one (h : H.IsHadamard) (g : Y.IsHadamard)
    (a : Exceptional H Y k u) (b : Exceptional Hᵀ Yᵀ l v) : k = 1 := by
  obtain ⟨i,hi,hiu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u} : Finset _).card < (dif Hᵀ Yᵀ v).card by rw [b.big,card_singleton]; omega)
  have hp : v ∈ dif H Y i := by simpa using hi
  have hk := a.rest i (row_mem hp) (by simpa using hiu)
  have hs : (rows H Y).card * (dif H Y i).card = n := by rw [hk,a.area]
  have eq : dif H Y i = {v} := by
    ext q
    rw [mem_singleton]
    refine ⟨fun hq => ?_, by rintro rfl; exact hp⟩
    by_contra ne
    have x := b.rest q (col_mem hq) ne
    rw [same_cols h g hs hq hp,b.big] at x
    omega
  rw [eq,card_singleton] at hk
  exact hk.symm

theorem single_change (h : H.IsHadamard) (g : Y.IsHadamard)
    (hi : dif H Y i = {p}) (hj : dif H Y j = {q}) (hpq : p ≠ q) :
    H i p * H j p = -(H i q * H j q) := by
  have eq := dot_change (signs h) (signs g) i j
  rw [dot_univ h,dot_univ g,hi,hj] at eq
  have hz : ({p} : Finset _) ∩ {q} = ∅ := by simp [hpq]
  rw [hz] at eq
  simp [dot] at eq
  omega

theorem singleton_of_one (a : Exceptional H Y 1 u) (hi : i ≠ u)
    (hp : p ∈ dif H Y i) : dif H Y i = {p} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp)
    (by rw [card_singleton,a.rest i (row_mem hp) hi])).symm

theorem not_exceptional (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 8 ≤ n)
    (a : Exceptional H Y 1 u) (b : Exceptional Hᵀ Yᵀ 1 v) : False := by
  have card : 1 < ((dif Hᵀ Yᵀ v).erase u).card := by
    by_cases hu : u ∈ dif Hᵀ Yᵀ v
    · rw [card_erase_of_mem hu,b.big]; decide
    · rw [erase_eq_of_notMem hu,b.big]; decide
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp card
  obtain ⟨iu,iv⟩ := mem_erase.mp hi
  obtain ⟨ju,jv⟩ := mem_erase.mp hj
  have di := singleton_of_one a iu (p := v) (by simpa using iv)
  have dj := singleton_of_one a ju (p := v) (by simpa using jv)
  have eq := half h hij ((signs h i v).mul (signs h j v))
  have allc : rows Hᵀ Yᵀ = univ := by
    apply eq_univ_of_card
    simpa using b.area
  have sub : univ \ dif H Y u ⊆ univ.filter fun p => H i p * H j p = H i v * H j v := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases pv : v = p
    · rw [pv]
    obtain ⟨t,ht⟩ := mem_rows.mp (show p ∈ rows Hᵀ Yᵀ by simp [allc])
    have pt : p ∈ dif H Y t := by simpa using ht
    have tu : t ≠ u := by rintro rfl; exact (mem_sdiff.mp hp).2 pt
    have dt := singleton_of_one a tu pt
    have e := single_change h g di dt pv
    have f := single_change h g dj dt pv
    have cancel (k) : H i k * H t k * (H j k * H t k) = H i k * H j k := by
      rw [show ∀ x y z : ℤ, x*z*(y*z)=x*y*(z*z) by intros; ring,
        (signs h t k).sq,mul_one]
    rw [← cancel v,e,f,neg_mul_neg,cancel]
  have le := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,a.big] at le
  omega

theorem no_plus_two (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 8 ≤ n) :
    dist H Y ≠ n + 2 := by
  intro he
  rcases loads h g hn he with pair|⟨k,u,a⟩
  · exact not_pairs h g hn he pair
  have he' := (dist_transpose H Y).trans he
  rcases loads h.transpose g.transpose hn he' with pair|⟨l,v,b⟩
  · exact not_pairs h.transpose g.transpose hn he' pair
  have ek := exceptional_one h g a b
  have el := exceptional_one h.transpose g.transpose b (k := l) (l := k)
    (u := v) (v := u) (by simpa using a)
  subst k; subst l
  exact not_exceptional h g hn a b

theorem gap (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 8 ≤ n)
    (hd : n < dist H Y) : n + 4 ≤ dist H Y := by
  have := no_plus_two h g hn
  have := four h hn
  have := dist_even h g hn
  omega

end Switch
