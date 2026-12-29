module

public import Switch.Bound

@[expose] public section
open Finset Matrix
namespace Switch
variable {n : ℕ} {H Y : Mat n} {i j p q : Fin n}

@[simp] theorem dif_symm (H Y : Mat n) (i) : dif Y H i = dif H Y i := by
  ext
  simp [ne_comm]

theorem rows_symm (H Y : Mat n) : rows Y H = rows H Y := by
  ext
  simp

theorem col_mem (hp : p ∈ dif H Y i) : p ∈ rows Hᵀ Yᵀ :=
  mem_rows.mpr ⟨i, by simpa using hp⟩

theorem row_mem (hp : p ∈ dif H Y i) : i ∈ rows H Y := mem_rows.mpr ⟨p, hp⟩

theorem same_change (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : (rows H Y).card * (dif H Y i).card = n)
    (hp : p ∈ dif H Y i) (hq : q ∈ dif H Y i) (hj : p ∈ dif H Y j) :
    q ∈ dif H Y j := by
  have he' : (rows Y H).card * (dif Y H i).card = n := by rw [rows_symm, dif_symm, he]
  have a := saturated h g he (row_mem hj) p hp q hq
  have b := saturated g h he' (show j ∈ rows Y H by rw [rows_symm]; exact row_mem hj)
  rw [dif_symm] at b
  specialize b p hp q hq
  rw [changed_sign (signs h) (signs g) hp, changed_sign (signs h) (signs g) hj,
      changed_sign (signs h) (signs g) hq] at b
  rw [mem_dif]
  intro heq
  rw [← heq] at b
  have := (signs h i q).mul (signs h j q)
  rw [neg_mul_neg, neg_mul, a] at b
  unfold Sign at this
  omega

theorem same_cols (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : (rows H Y).card * (dif H Y i).card = n)
    (hp : p ∈ dif H Y i) (hq : q ∈ dif H Y i) :
    dif Hᵀ Yᵀ p = dif Hᵀ Yᵀ q := by
  ext j
  simp only [mem_dif, transpose_apply]
  exact ⟨fun a => mem_dif.mp (same_change h g he hp hq (mem_dif.mpr a)),
    fun a => mem_dif.mp (same_change h g he hq hp (mem_dif.mpr a))⟩

theorem dot_even (h : H.IsHadamard) {s} (hz : dot H i j s = 0) : 2 ∣ s.card := by
  rw [dot_count h] at hz
  omega

theorem even_dif (h : H.IsHadamard) (g : Y.IsHadamard)
    (hr : rows H Y ≠ univ) (i) : 2 ∣ (dif H Y i).card := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ rows H Y := by
    by_contra! eq
    exact hr (eq_univ_of_forall eq)
  exact dot_even h (restricted h g (i := i) hj)

theorem strip_flat (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : dist H Y = n) (hi : i ∈ rows H Y) (hj : j ∈ rows H Y)
    {u} (hu : u ∈ rows H Y) : Flat H i j (dif H Y u) := by
  intro p hp q hq
  have a := saturated h g (exact_row h g he hu) hi p hp q hq
  have b := saturated h g (exact_row h g he hu) hj p hp q hq
  calc
    _ = (H u p * H i p) * (H u p * H j p) := by
      rw [show ∀ x y z : ℤ, x*y*(x*z)=x*x*(y*z) by intros; ring, (signs h u p).sq, one_mul]
    _ = _ := by
      rw [a, b, show ∀ x y z : ℤ, x*y*(x*z)=x*x*(y*z) by intros; ring,
        (signs h u q).sq, one_mul]

theorem even_union (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : dist H Y = n) (hr : rows H Y ≠ univ)
    (s : Finset (Fin n)) (hs : s ⊆ rows Hᵀ Yᵀ)
    (closed : ∀ i, ∀ p ∈ dif H Y i, p ∈ s → dif H Y i ⊆ s) : 2 ∣ s.card := by
  let f := dif Hᵀ Yᵀ
  rw [card_eq_sum_card_fiberwise (f := f) (t := s.image f)
    (fun _ hq => mem_image_of_mem _ hq)]
  apply dvd_sum
  intro b hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  obtain ⟨i, hi⟩ := mem_rows.mp (hs hp)
  have hip : p ∈ dif H Y i := by simpa using hi
  have fib : (s.filter fun q => f q = f p) = dif H Y i := by
    ext q
    rw [mem_filter]
    constructor
    · rintro ⟨_,hq⟩
      have hiq : i ∈ f q := hq.symm ▸ (show i ∈ f p from hi)
      simpa [f] using hiq
    · intro hq
      exact ⟨closed i p hip hp hq, same_cols h g (exact_row h g he (row_mem hip)) hq hip⟩
  rw [fib]
  exact even_dif h g hr i

theorem strip_orth (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : (rows H Y).card * (dif H Y i).card = n)
    (hp : p ∈ dif H Y i) (hq : q ∉ dif H Y i) :
    dot Hᵀ p q (rows H Y) = 0 := by
  have tot : ∑ j, dot H i j (dif H Y i) * H j q = 0 := by
    simp only [dot, sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    simp_rw [mul_assoc]
    rw [← mul_sum]
    have hkq : k ≠ q := by rintro rfl; contradiction
    have z := dot_univ h.transpose k q
    simp only [dot, transpose_apply, ite_eq_right hkq] at z
    rw [z, mul_zero]
  have eq : ∑ j ∈ rows H Y, dot H i j (dif H Y i) * H j q = 0 := by
    rw [← tot]
    exact sum_subset (subset_univ _) fun j _ hj => by rw [restricted h g hj, zero_mul]
  have e (j) (hj : j ∈ rows H Y) :
      dot H i j (dif H Y i) = ((dif H Y i).card : ℤ) * (H i p * H j p) := by
    unfold dot
    rw [sum_congr rfl (fun k hk => saturated h g he hj k hk p hp), sum_const, nsmul_eq_mul]
  have hh : ((dif H Y i).card : ℤ) * H i p * dot Hᵀ p q (rows H Y) = 0 := by
    rw [← eq, dot, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [e j hj, transpose_apply, transpose_apply]
    ring
  have hpos := card_pos.mpr (show (dif H Y i).Nonempty from ⟨p,hp⟩)
  have hu : H i p ≠ 0 := by rcases signs h i p with hh|hh <;> omega
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by positivity) hu)

end Switch
