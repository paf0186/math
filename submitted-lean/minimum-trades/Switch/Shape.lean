module

public import Switch.Strip

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y : Mat n} {i j p q : Fin n}

theorem dot_four (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : dist H Y = n) (hr : rows H Y ≠ univ) (hi : i ∈ rows H Y)
    (hj : j ∈ rows H Y) (hz : dot H i j (rows Hᵀ Yᵀ) = 0) :
    4 ∣ (rows Hᵀ Yᵀ).card := by
  have hv : 2 ∣ ((rows Hᵀ Yᵀ).filter fun k => H i k * H j k = -1).card := by
    apply even_union h g he hr _ (filter_subset _ _)
    intro u k hk hk' t ht
    exact mem_filter.mpr ⟨col_mem ht, (strip_flat h g he hi hj (row_mem hk)
      t ht k hk).trans (mem_filter.mp hk').2⟩
  rw [dot_count h] at hz
  omega

theorem proper_rect (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4)
    (he : dist H Y = n) (hr : rows H Y ≠ univ) (hc : rows Hᵀ Yᵀ ≠ univ)
    (hi : i ∈ rows H Y) : dif H Y i = rows Hᵀ Yᵀ := by
  apply Subset.antisymm (fun _ hk => col_mem hk)
  intro q hq
  by_contra hqi
  obtain ⟨p, hp⟩ := mem_rows.mp hi
  have hz := strip_orth h g (exact_row h g he hi) hp hqi
  have hu := dot_four h.transpose g.transpose (by rw [dist_transpose, he]) hc
    (col_mem hp) hq (by simpa using hz)
  rw [transpose_transpose, transpose_transpose] at hu
  have dvd := Nat.mul_dvd_mul hu (even_dif h g hr i)
  rw [exact_row h g he hi] at dvd
  omega

theorem four_patterns (h : H.IsHadamard) {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    4 * (univ.filter (fun k => H u k * H v k = -1 ∧ H u k * H w k = -1)).card = n := by
  have term (k) :
      4 * (if H u k * H v k = -1 ∧ H u k * H w k = -1 then (1:ℤ) else 0) =
      1 - H u k * H v k - H u k * H w k + H v k * H w k := by
    rcases signs h u k with a|a <;> rcases signs h v k with b|b <;>
      rcases signs h w k with c|c <;> norm_num [a,b,c]
  have he := sum_congr (s₁ := univ) rfl (fun k _ => term k)
  rw [← mul_sum, sum_boole, sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at he
  have uv := dot_univ h u v
  have uw := dot_univ h u w
  have vw := dot_univ h v w
  simp [dot, huv, huw, hvw] at uv uw vw
  rw [uv, uw, vw] at he
  simp at he
  exact_mod_cast he

theorem at_most_two (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4)
    (he : dist H Y = n) (hr : rows H Y ≠ univ) (hc : rows Hᵀ Yᵀ = univ)
    (hi : i ∈ rows H Y) (hj : j ∈ rows H Y) (hij : i ≠ j)
    {k} (hk : k ∈ rows H Y) : k = i ∨ k = j := by
  by_contra! bad
  have hv : 2 ∣ (univ.filter
      (fun t => H i t * H j t = -1 ∧ H i t * H k t = -1)).card := by
    apply even_union h g he hr _ (by rw [hc]; apply subset_univ)
    intro u a ha ha' b hb
    obtain ⟨ab, ac⟩ := (mem_filter.mp ha').2
    exact mem_filter.mpr ⟨mem_univ _, (strip_flat h g he hi hj (row_mem ha)
      b hb a ha).trans ab, (strip_flat h g he hi hk (row_mem ha) b hb a ha).trans ac⟩
  have h4 := four_patterns h hij (Ne.symm bad.1) (Ne.symm bad.2)
  omega

end Switch
