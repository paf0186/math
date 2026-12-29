module

public import Switch.Loads

@[expose] public section
open Finset Matrix
namespace Switch
variable {n : ℕ} {H Y : Mat n} {i j p q : Fin n}

theorem quarter (h : H.IsHadamard) {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {s t : ℤ} (hs : Sign s) (ht : Sign t) :
    4 * (univ.filter (fun k => H u k * H v k = s ∧ H u k * H w k = t)).card = n := by
  have term (k) :
      4 * (if H u k * H v k = s ∧ H u k * H w k = t then (1:ℤ) else 0) =
      1 + s*(H u k * H v k) + t*(H u k * H w k) + s*t*(H v k * H w k) := by
    rcases signs h u k with a|a <;> rcases signs h v k with b|b <;>
      rcases signs h w k with c|c <;> rcases hs with x|x <;> rcases ht with y|y <;>
      norm_num [a,b,c,x,y]
  have he := sum_congr (s₁ := univ) rfl (fun k _ => term k)
  rw [← mul_sum, sum_boole, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum] at he
  have uv := dot_univ h u v
  have uw := dot_univ h u w
  have vw := dot_univ h v w
  simp [dot, huv, huw, hvw] at uv uw vw
  rw [uv, uw, vw] at he
  simp at he
  exact_mod_cast he

theorem outside_pair (h : H.IsHadamard) (g : Y.IsHadamard)
    (hpq : p ≠ q) (eq : dif H Y i = {p,q}) (hj : j ∉ rows H Y) :
    H j p * H j q = -(H i p * H i q) := by
  have hz := restricted h g (i := i) hj
  rw [eq, dot, sum_pair hpq] at hz
  rcases signs h j p with a|a <;> rcases signs h j q with b|b <;>
    rcases signs h i p with c|c <;> rcases signs h i q with d|d <;>
    simp [a,b,c,d] at hz ⊢

theorem pair_eq (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 8 ≤ n)
    (pair : Pairs H Y) (hp : p ∈ dif H Y i) (hp' : p ∈ dif H Y j) :
    dif H Y i = dif H Y j := by
  have other (a) (hx : p ∈ dif H Y a) : ∃ q, p ≠ q ∧ dif H Y a = {p,q} := by
    obtain ⟨b,c,ne,eq⟩ := card_eq_two.mp (pair.2 a (row_mem hx))
    rw [eq, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨_,ne,eq⟩
    · exact ⟨_,Ne.symm ne,eq.trans (pair_comm _ _)⟩
  obtain ⟨a,pa,ei⟩ := other i hp
  obtain ⟨b,pb,ej⟩ := other j hp'
  by_cases ab : a = b
  · rw [ei,ej,ab]
  have sm (x y : Fin n) : Sign (-(H x p * H x y)) := by
    rcases (signs h x p).mul (signs h x y) with z|z <;> simp [z,Sign]
  have cnt := quarter h.transpose pa pb ab (sm i a) (sm j b)
  have le : (univ \ rows H Y).card ≤
      (univ.filter (fun k => Hᵀ p k * Hᵀ a k = -(H i p * H i a) ∧
        Hᵀ p k * Hᵀ b k = -(H j p * H j b))).card := by
    apply card_le_card
    intro k hk
    have nk := (mem_sdiff.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _,outside_pair h g pa ei nk,outside_pair h g pb ej nk⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at le
  have := pair.1
  omega

theorem not_pairs (h : H.IsHadamard) (g : Y.IsHadamard) (hn : 8 ≤ n)
    (he : dist H Y = n + 2) (pair : Pairs H Y) : False := by
  have uniform (i) {p q : Fin n} (hp : p ∈ dif H Y i) (hq : q ∈ dif H Y i) :
      dif Hᵀ Yᵀ p = dif Hᵀ Yᵀ q := by
    ext j
    have flip (k) : j ∈ dif Hᵀ Yᵀ k ↔ k ∈ dif H Y j := by simp
    rw [flip,flip]
    exact ⟨fun a => (pair_eq h g hn pair hp a) ▸ hq,
      fun a => (pair_eq h g hn pair hq a) ▸ hp⟩
  rcases loads h.transpose g.transpose hn (by rw [dist_transpose,he]) with pc|⟨l,u,ex⟩
  · let R := rows H Y
    let f := dif H Y
    have evenR : 2 ∣ R.card := by
      rw [card_eq_sum_card_fiberwise (f := f) (t := R.image f)
        (fun _ hq => mem_image_of_mem _ hq)]
      apply dvd_sum
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      obtain ⟨p,hp⟩ := mem_rows.mp hi
      have fib : (R.filter fun j => f j = f i) = dif Hᵀ Yᵀ p := by
        ext j
        have flip : j ∈ dif Hᵀ Yᵀ p ↔ p ∈ dif H Y j := by simp
        rw [mem_filter, flip]
        constructor
        · rintro ⟨_,eq⟩
          change p ∈ f j
          rw [eq]
          exact hp
        · intro hj
          exact ⟨row_mem hj,pair_eq h g hn pair hj hp⟩
      rw [fib, pc.2 p (col_mem hp)]
    have dvd := four h hn
    have a : R.card * 2 = n + 2 := pair.1
    omega
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (dif Hᵀ Yᵀ u).card by rw [ex.big]; omega)
    have hui : u ∈ dif H Y i := by simpa using hi
    obtain ⟨q,hq,hqu⟩ := exists_mem_notMem_of_card_lt_card
      (show ({u} : Finset _).card < (dif H Y i).card by rw [pair.2 i (row_mem hui)]; simp)
    have x := ex.rest q (col_mem hq) (by simpa using hqu)
    rw [uniform i hq hui,ex.big] at x
    omega

end Switch
