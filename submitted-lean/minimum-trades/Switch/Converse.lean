module

public import Switch.Classification

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y : Mat n} {i j : Fin n}

theorem off_rect (h : H.IsHadamard) {R C : Finset (Fin n)} (area : R.card * C.card = n)
    (flat : ∀ i ∈ R, ∀ j ∈ R, Flat H i j C)
    (hi : i ∈ R) (hj : j ∉ R) : dot H i j C = 0 := by
  by_cases hc : C = ∅
  · simp [dot,hc]
  obtain ⟨p,hp⟩ := ne_empty_iff_nonempty.mp hc
  have eq (k) (hk : k ∈ R) : dot H i k C ^ 2 = (C.card : ℤ)^2 := by
    unfold dot
    rw [sum_congr rfl (fun q hq => flat i hi k hk q hq p hp), sum_const, nsmul_eq_mul,
      mul_pow, pow_two (H i p * H k p), ((signs h i p).mul (signs h k p)).sq, mul_one]
  have ha : (R.card : ℤ) * C.card = n := by exact_mod_cast area
  have ub : ∑ k ∈ insert j R, dot H i k C ^ 2 ≤ ∑ k, dot H i k C ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [parseval h, sum_insert hj, sum_congr rfl eq, sum_const, nsmul_eq_mul, ← ha] at ub
  nlinarith

theorem rectangle_ok (h : H.IsHadamard) (g : Signs Y) (a : Rectangle H Y) :
    Y.IsHadamard ∧ dist H Y = n := by
  obtain ⟨R,C,area,flat,d⟩ := a
  have difs (i) : dif H Y i = if i ∈ R then C else ∅ := by
    ext k
    by_cases hi : i ∈ R <;> simp [hi,d]
  constructor
  · apply had_of_dot g
    intro i j hij
    have t := dot_change (signs h) g i j
    rw [difs, difs, dot_univ h, ite_eq_right hij] at t
    have empty (i j) : dot H i j ∅ = 0 := by simp [dot]
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · simp [hi,hj] at t
      omega
    · simp [hi,hj,off_rect h area flat hi hj,empty] at t
      omega
    · simp [hi,hj,dot_swap H i j C,off_rect h area flat hj hi,empty] at t
      omega
    · simp [hi,hj,empty] at t
      omega
  · simp only [dist, difs, apply_ite Finset.card, card_empty]
    rw [← sum_filter]
    simpa using area

theorem copy_count (h : H.IsHadamard) (hij : i ≠ j) (a : CopyRow H Y i j) :
    2 * (dif H Y i).card = n := by
  obtain ⟨s,hs,e⟩ := a
  have eq : dif H Y i = univ.filter fun k => H i k * H j k = -s := by
    ext k
    rw [mem_dif, e, mem_filter, and_iff_right (mem_univ k)]
    rcases signs h i k with x|x <;> rcases signs h j k with y|y <;>
      rcases hs with z|z <;> simp [x,y,z]
  rw [eq]
  exact half h hij (by rcases hs with hh|hh <;> simp [hh,Sign])

theorem exchange_ok (h : H.IsHadamard) (g : Signs Y) (a : Exchange H Y) :
    Y.IsHadamard ∧ dist H Y = n := by
  obtain ⟨i,j,hij,ij,ji,rest⟩ := a
  constructor
  · let p := Equiv.swap i j
    have copy (u) : CopyRow H Y u (p u) := by
      by_cases a : u = i
      · subst u; simpa [p] using ij
      by_cases b : u = j
      · subst u; simpa [p] using ji
      refine ⟨1,Or.inl rfl, fun k => ?_⟩
      simp [p, Equiv.swap_apply_of_ne_of_ne a b, rest u a b]
    apply had_of_dot g
    intro u v huv
    obtain ⟨s,_,es⟩ := copy u
    obtain ⟨t,_,et⟩ := copy v
    have eq : dot Y u v univ = s*t * dot H (p u) (p v) univ := by
      rw [dot,dot,mul_sum]
      apply sum_congr rfl
      intro k _
      rw [es,et]; ring
    rw [eq, dot_univ h, ite_eq_right (p.injective.ne huv), mul_zero]
  · have eq : dist H Y = ∑ k ∈ ({i,j} : Finset _), (dif H Y k).card := by
      symm
      apply sum_subset (subset_univ _)
      intro k _ hk
      simp at hk
      simp [dif,rest k hk.1 hk.2]
    rw [eq, sum_pair hij]
    have e := copy_count h hij ij
    have f := copy_count h (Ne.symm hij) ji
    omega

theorem diagonal_ok (h : H.IsHadamard) (g : Signs Y) (a : Diagonal H Y) :
    Y.IsHadamard ∧ dist H Y = n := by
  obtain ⟨p,hp,skew⟩ := a
  constructor
  · apply had_of_dot g
    intro i j hij
    have eq := diag_dot (signs h) g hp hij
    rw [dot_univ h, ite_eq_right hij, skew i j hij] at eq
    omega
  · simp [dist,hp]

theorem minimum_iff (h : H.IsHadamard) (g : Signs Y) (hn : n % 8 = 4) :
    Y.IsHadamard ∧ dist H Y = n ↔ MinimumForm H Y := by
  constructor
  · rintro ⟨gy,d⟩
    exact classify h gy hn d
  · rintro (r|e|e|d)
    · exact rectangle_ok h g r
    · exact exchange_ok h g e
    · simpa [dist_transpose] using exchange_ok (Y := Yᵀ) h.transpose (fun i j => g j i) e
    · exact diagonal_ok h g d

end Switch
