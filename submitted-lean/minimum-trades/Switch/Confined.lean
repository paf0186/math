module

public import Switch.Proper

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j p : Fin n}

theorem two_cover (h : H.IsHadamard) (g : Y.IsHadamard)
    (hn : n % 8 = 4) (big : 8 ≤ n) (he : dist H Y = n) (hc : rows Hᵀ Yᵀ = univ)
    {C : Finset (Fin n)} (size : C.card * 2 = n) (ij : i ≠ j) (flat : Flat H i j C)
    (cov : C ⊆ dif H Y i ∪ dif H Y j) : ∀ k ∈ rows H Y, k = i ∨ k = j := by
  have hr : rows H Y ≠ univ := by
    intro full
    have le := (card_le_card cov).trans (card_union_le _ _)
    rw [full_one h g (by omega) he full,full_one h g (by omega) he full] at le
    omega
  have either : i ∈ rows H Y ∨ j ∈ rows H Y := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < C.card by omega)
    exact (mem_union.mp (cov hp)).imp row_mem row_mem
  intro k hk
  by_contra! bad
  have aux (u v) (uv : u ≠ v) (hu : u ∈ rows H Y) (ku : k ≠ u) (kv : k ≠ v)
      (hf : Flat H u v C) (cover : C ⊆ dif H Y u ∪ dif H Y v) : False := by
    have nv : v ∉ rows H Y := by
      intro hv
      exact (at_most_two h g hn he hr hc hu hk (Ne.symm ku) hv).elim (Ne.symm uv) (Ne.symm kv)
    have sub : C ⊆ dif H Y u := by
      intro x hx
      exact (mem_union.mp (cover hx)).resolve_right fun a => nv (row_mem a)
    have small := flat_three h uv (Ne.symm ku) (Ne.symm kv) hf
      (fun x hx y hy => saturated h g (exact_row h g he hu) hk x (sub hx) y (sub hy))
    omega
  rcases either with hi|hj
  · exact aux i j ij hi bad.1 bad.2 flat cov
  · apply aux j i (Ne.symm ij) hj bad.2 bad.1
    · intro p hp q hq
      rw [mul_comm,mul_comm (H j q)]
      exact flat p hp q hq
    · rwa [union_comm]

theorem full_cover (t : Triangle H Y Z)
    (a : rows Hᵀ Yᵀ = univ) (b : rows Hᵀ Zᵀ = univ) : OnTwo H Y Z := by
  have hn := t.big
  obtain ⟨p,hp⟩ := nonempty_of_dist t.tr.yz (by omega)
  have two := two_in_column t a b hp
  have size := exact_row t.tr.g t.tr.f t.tr.yz hp
  rw [two] at size
  obtain ⟨hr,hc⟩ := half_rows t.tr.g t.tr.f t.hn hn t.tr.yz size
  rw [transpose_transpose,transpose_transpose] at hc
  have c : Proper Y Z := ⟨hc,hr⟩
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp two
  have pair : rows Y Z = {i,j} := by
    have := c.tr.eq t.tr.g t.tr.f t.hn t.tr.yz hp
    simpa [eq,eq_comm] using this
  have hi : i ∈ rows Y Z := by simp [pair]
  have hj : j ∈ rows Y Z := by simp [pair]
  have flat := saturated t.g t.f (exact_row t.g t.f t.yz hi) hj
  rw [c.eq t.g t.f t.hn t.yz hi] at flat
  have cover : rows Yᵀ Zᵀ ⊆ dif Y H i ∪ dif Y H j := by
    intro q hq
    have y := c.tr.eq t.tr.g t.tr.f t.hn t.tr.yz hq
    rw [transpose_transpose,transpose_transpose,pair] at y
    have sub : dif Yᵀ Zᵀ q ⊆ dif Hᵀ Yᵀ q ∪ dif Hᵀ Zᵀ q := by
      intro k hk
      rw [dif_triangle (signs t.tr.h) (signs t.tr.g) (signs t.tr.f)] at hk
      exact mem_union.mpr (hk.imp And.left And.right)
    have equ := eq_of_subset_of_card_le sub (by
      apply le_trans (card_union_le _ _)
      rw [full_one t.tr.h t.tr.g (by omega) t.tr.xy a,full_one t.tr.h t.tr.f (by omega) t.tr.xz b,
        two_in_column t a b hq])
    obtain ⟨k,hk⟩ := mem_rows.mp (show q ∈ rows Hᵀ Yᵀ by simp [a])
    have kpair : k ∈ ({i,j} : Finset _) := by rw [← y,equ]; exact mem_union_left _ hk
    rw [mem_insert,mem_singleton] at kpair
    have ckh := (col_flip H Y q k).mp hk
    rcases kpair with rfl|rfl
    · exact mem_union_left _ (by simpa [ne_comm] using ckh)
    · exact mem_union_right _ (by simpa [ne_comm] using ckh)
  have conf := two_cover t.g t.h t.hn hn ((dist_symm H Y).trans t.xy)
    (by rw [rows_symm,a]) size ij flat cover
  refine ⟨i,j,ij,?_⟩
  intro k ki kj q
  have ny : k ∉ rows Y H := fun hk => (conf k hk).elim ki kj
  have nz : k ∉ rows Y Z := by simp [pair,ki,kj]
  exact ⟨outside ny q,(outside ny q).trans (outside nz q).symm⟩

theorem full_cols (t : Triangle H Y Z) (a : rows Hᵀ Yᵀ = univ) : OnTwo H Y Z := by
  by_cases b : rows Hᵀ Zᵀ = univ
  · exact full_cover t a b
  · exact (full_cover t.swap (by rw [rows_symm,a]) (other_full t.tr a b)).swap

theorem nonproper (t : Triangle H Y Z) (ha : ¬ Proper H Y) : Confined H Y Z := by
  by_cases a : rows H Y = univ
  · exact .inr (full_cols t.tr (by simpa using a))
  · exact .inl (full_cols t (by by_contra bad; exact ha ⟨a,bad⟩))

theorem triangle_confined (t : Triangle H Y Z) : Confined H Y Z := by
  by_cases a : Proper H Y
  · by_cases b : Proper H Z
    · by_cases c : Proper Y Z
      · exact (proper_impossible t a b c).elim
      · exact (nonproper t.rotate c).rotate.rotate
    · have nb : ¬ Proper Z H := by simpa [Proper,rows_symm H Z,rows_symm Hᵀ Zᵀ] using b
      exact (nonproper t.rotate.rotate nb).rotate
  · exact nonproper t a

end Switch
