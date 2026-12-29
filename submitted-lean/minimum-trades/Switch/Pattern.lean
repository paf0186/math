module

public import Switch.Mask

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j k p q : Fin n}

variable {S : Mask n} {s : ℤ}

def pattern (H : Mat n) (i j : Fin n) (s : ℤ) : Mask n :=
  fun k => if k = i then univ else if k = j then side H j i s else ∅

def RowPattern (H : Mat n) (S : Mask n) : Prop :=
  ∃ i j s, i ≠ j ∧ Sign s ∧ S = pattern H i j s

def Pattern (H : Mat n) (S : Mask n) := RowPattern H S ∨ RowPattern Hᵀ (tr S)

theorem pair_size (ij : i ≠ j) (out : ∀ k, k ≠ i → k ≠ j → S k = ∅) :
    holes S = (S i).card + (S j).card := by
  have sub : ({i,j} : Finset (Fin n)) ⊆ univ := subset_univ _
  unfold holes
  rw [← sum_subset sub]
  · simp [ij]
  · intro k _ hk
    simp only [mem_insert,mem_singleton,not_or] at hk
    simp [out k hk.1 hk.2]

theorem pattern_size (h : H.IsHadamard) (ij : i ≠ j) (hs : Sign s) :
    2 * holes (pattern H i j s) = 3 * n := by
  rw [pair_size ij (by intro k ki kj; simp [pattern,ki,kj])]
  simp only [pattern,Ne.symm ij,ite_true,ite_false,card_univ,Fintype.card_fin,side]
  have := half h (Ne.symm ij) hs
  omega

theorem on_rows (H Y : Mat n)
    (out : ∀ k, k ≠ i → k ≠ j → ∀ p, H k p = Y k p) :
    rows H Y ⊆ {i,j} := by
  intro k hk
  obtain ⟨p,hp⟩ := mem_rows.mp hk
  by_contra bad
  simp only [mem_insert,mem_singleton,not_or] at bad
  exact mem_dif.mp hp (out k bad.1 bad.2 p)

theorem fixed_entry (h : H.IsHadamard) (g : Y.IsHadamard) (ij : i ≠ j)
    (sub : rows H Y ⊆ {i,j}) (hp : p ∉ dif H Y i) :
    dif H Y i ⊆ side H i j (-(H i p * H j p)) := by
  intro q hq
  have ne : H i p * H j p ≠ H i q * H j q :=
    fun e => hp (constant_on_side h g ij sub hq e)
  rw [mem_side]
  have a := (signs h i p).mul (signs h j p)
  have b := (signs h i q).mul (signs h j q)
  unfold Sign at a b
  omega

theorem two_pattern (t : Triangle H Y Z) (ij : i ≠ j)
    (out : ∀ k, k ≠ i → k ≠ j → ∀ p, H k p = Y k p ∧ H k p = Z k p)
    (hp : p ∉ vary H Y Z j) : RowPattern H (vary H Y Z) := by
  let s := -(H j p * H i p)
  have hs : Sign s := ((signs t.h j p).mul (signs t.h i p)).neg
  have sub : vary H Y Z j ⊆ side H j i s := by
    have a := on_rows H Y (i := j) (j := i) (fun k x y q => (out k y x q).1)
    have b := on_rows H Z (i := j) (j := i) (fun k x y q => (out k y x q).2)
    exact union_subset (fixed_entry t.h t.g (Ne.symm ij) a (fun u => hp (mem_union_left _ u)))
      (fixed_entry t.h t.f (Ne.symm ij) b (fun u => hp (mem_union_right _ u)))
  refine ⟨i,j,s,ij,hs,holes_eq ?_ ?_⟩
  · intro k
    by_cases a : k = i
    · simp [pattern,a]
    by_cases b : k = j
    · subst k
      simpa [pattern,Ne.symm ij] using sub
    intro q hq
    exact ((mem_union.mp hq).elim (fun u => mem_dif.mp u (out k a b q).1)
      (fun u => mem_dif.mp u (out k a b q).2)).elim
  · have := t.size
    have := pattern_size t.h ij hs
    omega

theorem row_pattern (t : Triangle H Y Z) (o : OnTwo H Y Z) : RowPattern H (vary H Y Z) := by
  obtain ⟨i,j,ij,out⟩ := o
  by_cases a : ∃ p, p ∉ vary H Y Z j
  · obtain ⟨p,hp⟩ := a
    exact two_pattern t ij out hp
  by_cases b : ∃ p, p ∉ vary H Y Z i
  · obtain ⟨p,hp⟩ := b
    exact two_pattern t (Ne.symm ij) (fun k u v => out k v u) hp
  push Not at a b
  have eq := t.size
  have zero (k) (ki : k ≠ i) (kj : k ≠ j) : vary H Y Z k = ∅ := by
    ext q
    simp [vary,(out k ki kj q).1.symm,(out k ki kj q).2.symm]
  rw [pair_size ij zero,eq_univ_of_forall a,eq_univ_of_forall b,card_univ,Fintype.card_fin] at eq
  have := t.big
  omega

theorem triangle_pattern (t : Triangle H Y Z) : Pattern H (vary H Y Z) := by
  rcases triangle_confined t with a|a
  · exact .inl (row_pattern t a)
  · exact .inr (by rw [tr_vary]; exact row_pattern t.tr a)

end Switch
