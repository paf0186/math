module

public import Switch.Forms

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y : Mat n} {i j : Fin n}

theorem dot_change (h : Signs H) (g : Signs Y) (i j) :
    dot H i j univ - dot Y i j univ =
      2 * (dot H i j (dif H Y i) + dot H i j (dif H Y j) -
        2 * dot H i j (dif H Y i ∩ dif H Y j)) := by
  have hi : dif H Y i ∩ dif H Y j =
      univ.filter (fun k => H i k ≠ Y i k ∧ H j k ≠ Y j k) := by ext; simp
  rw [hi]
  unfold dot dif
  rw [← sum_sub_distrib, sum_filter, sum_filter, sum_filter, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases a : H i k = Y i k <;> by_cases b : H j k = Y j k <;>
    simp only [a,b, true_and, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
      ite_false, ite_true, and_false]
  all_goals
    try rw [changed_sign h g (mem_dif.mpr a)]
    try rw [changed_sign h g (mem_dif.mpr b)]
    ring

theorem diag_dot (h : Signs H) (g : Signs Y)
    {p : Equiv.Perm (Fin n)} (hd : ∀ i, dif H Y i = {p i}) (hij : i ≠ j) :
    dot H i j univ - dot Y i j univ =
      2 * (H i (p i)*H j (p i) + H i (p j)*H j (p j)) := by
  rw [dot_change h g, hd, hd]
  have dz : ({p i} : Finset _) ∩ {p j} = ∅ := by simp [p.injective.ne hij]
  simp [dz, dot]

theorem full_diag (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 0 < n)
    (he : dist H Y = n) (hr : rows H Y = univ) (hc : rows Hᵀ Yᵀ = univ) :
    Diagonal H Y := by
  have sing (i) : ∃ p, dif H Y i = {p} := by
    apply card_eq_one.mp
    have a := exact_row h g he (i := i) (by simp [hr])
    rw [hr, card_univ, Fintype.card_fin] at a
    exact Nat.eq_of_mul_eq_mul_left hn (a.trans (Nat.mul_one _).symm)
  choose f hf using sing
  have sur : Function.Surjective f := by
    intro p
    obtain ⟨i,hi⟩ := mem_rows.mp (show p ∈ rows Hᵀ Yᵀ by simp [hc])
    have hp : p ∈ dif H Y i := by simpa using hi
    exact ⟨i, by simpa [hf,eq_comm] using hp⟩
  let p := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp sur)
  refine ⟨p, hf, ?_⟩
  intro i j hij
  have a := diag_dot (signs h) (signs g) (p := p) hf hij
  rw [dot_univ h, dot_univ g] at a
  omega

theorem classify (h : H.IsHadamard) (g : Y.IsHadamard)
    (hn : n % 8 = 4) (he : dist H Y = n) : MinimumForm H Y := by
  by_cases hr : rows H Y = univ
  · by_cases hc : rows Hᵀ Yᵀ = univ
    · exact .inr (.inr (.inr (full_diag h g (by omega) he hr hc)))
    · rcases one_full h.transpose g.transpose hn (by rw [dist_transpose, he]) hc
        (by simpa using hr) with a|a
      · exact .inl (rectangle_transpose h a)
      · exact .inr (.inr (.inl a))
  · by_cases hc : rows Hᵀ Yᵀ = univ
    · rcases one_full h g hn he hr hc with a|a
      · exact .inl a
      · exact .inr (.inl a)
    · exact .inl (rect_of_constant h g (by omega) he fun _ hi => proper_rect h g hn he hr hc hi)

end Switch
