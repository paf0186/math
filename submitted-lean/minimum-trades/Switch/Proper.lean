module

public import Switch.Triangle

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j p : Fin n}

theorem dif_count_triangle (h : Signs H) (g : Signs Y) (f : Signs Z) (i) :
    (dif Y Z i).card + 2 * (dif H Y i ∩ dif H Z i).card =
      (dif H Y i).card + (dif H Z i).card := by
  have e : dif Y Z i = (dif H Y i ∪ dif H Z i) \ (dif H Y i ∩ dif H Z i) := by
    ext p
    rw [dif_triangle h g f,mem_sdiff,mem_union,mem_inter]
    tauto
  rw [e,card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
  have := card_union_add_card_inter (dif H Y i) (dif H Z i)
  have := card_le_card (s := dif H Y i ∩ dif H Z i) (t := dif H Y i ∪ dif H Z i)
    (inter_subset_left.trans subset_union_left)
  omega

theorem common_cell (t : Triangle H Y Z) :
    ∃ i p, p ∈ dif H Y i ∧ p ∈ dif H Z i := by
  by_contra! bad
  have eq : dist Y Z = dist H Y + dist H Z := by
    unfold dist
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have emp : dif H Y i ∩ dif H Z i = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact disjoint_left.mpr (bad i)
    simpa [emp] using dif_count_triangle (signs t.h) (signs t.g) (signs t.f) i
  rw [t.xy,t.xz,t.yz] at eq
  have := t.big
  omega

def Proper (H Y : Mat n) := rows H Y ≠ univ ∧ rows Hᵀ Yᵀ ≠ univ

theorem Proper.tr (h : Proper H Y) : Proper Hᵀ Yᵀ := ⟨h.2,by simpa using h.1⟩

theorem Proper.eq (a : Proper H Y) (h : H.IsHadamard) (g : Y.IsHadamard)
    (hn : n % 8 = 4) (he : dist H Y = n) (hi : i ∈ rows H Y) :
    dif H Y i = rows Hᵀ Yᵀ := proper_rect h g hn he a.1 a.2 hi

theorem coincident_row (t : Triangle H Y Z) (a : Proper H Y) (b : Proper H Z)
    (hi : i ∈ rows H Y) (hj : i ∈ rows H Z) (e : dif H Y i = dif H Z i) : False := by
  have same (A B : Mat n) (ha : A.IsHadamard) (hb : B.IsHadamard)
      (da : dist H A = n) (_db : dist H B = n) (ia : i ∈ rows H A)
      (_ib : i ∈ rows H B) (eq : dif H A i = dif H B i) :
      rows H A ⊆ rows H B := by
    intro j hja
    by_contra hjb
    obtain ⟨p,hp⟩ := mem_rows.mp ia
    have flat := saturated t.h ha (exact_row t.h ha da ia) hja
    have eq0 := restricted t.h hb (i := i) hjb
    rw [← eq,dot,sum_congr rfl (fun k hk => flat k hk p hp),sum_const,nsmul_eq_mul] at eq0
    have pos := card_pos.mpr (mem_rows.mp ia)
    rcases (signs t.h i p).mul (signs t.h j p) with s|s <;> rw [s] at eq0 <;> simp only [mul_one, mul_neg, neg_eq_zero, Nat.cast_eq_zero] at eq0 <;> omega
  have u := same Y Z t.g t.f t.xy t.xz hi hj e
  have v := same Z Y t.f t.g t.xz t.xy hj hi e.symm
  have ec := e
  rw [a.eq t.h t.g t.hn t.xy hi,b.eq t.h t.f t.hn t.xz hj] at ec
  obtain ⟨j,hj'⟩ := nonempty_of_dist t.yz (by have := t.big; omega)
  obtain ⟨q,hq⟩ := mem_rows.mp hj'
  rw [dif_triangle (signs t.h) (signs t.g) (signs t.f)] at hq
  rcases hq with ⟨hy,hz⟩|⟨hy,hz⟩
  · apply hz
    rw [b.eq t.h t.f t.hn t.xz (u (row_mem hy)),← ec]
    exact col_mem hy
  · apply hy
    rw [a.eq t.h t.g t.hn t.xy (v (row_mem hz)),ec]
    exact col_mem hz

theorem proper_impossible (t : Triangle H Y Z)
    (a : Proper H Y) (b : Proper H Z) (c : Proper Y Z) : False := by
  obtain ⟨i,p,hp,hq⟩ := common_cell t
  by_cases hi : i ∈ rows Y Z
  · have hv : p ∉ rows Yᵀ Zᵀ := by
      rw [← c.eq t.g t.f t.hn t.yz hi,dif_triangle (signs t.h) (signs t.g) (signs t.f)]
      tauto
    apply coincident_row t.tr a.tr b.tr (col_mem hp) (col_mem hq)
    ext j
    rw [mem_dif,mem_dif,outside hv]
  · apply coincident_row t a b (row_mem hp) (row_mem hq)
    ext k
    simp [outside hi]

end Switch
