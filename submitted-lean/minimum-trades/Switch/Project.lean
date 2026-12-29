module

public import Switch.Confined

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j k p q : Fin n}

theorem project_on (h : H.IsHadamard) (g : Y.IsHadamard) (R : Finset (Fin n))
    (sub : rows H Y ⊆ R) (i p : Fin n) :
    ∑ j ∈ R, H i p * H j p * dot H i j (dif H Y i) =
      if p ∈ dif H Y i then (n : ℤ) else 0 := by
  rw [← project h]
  exact sum_subset (subset_univ _) fun j _ hj => by
    rw [restricted h g (fun a => hj (sub a)),mul_zero]

theorem self_dot (h : H.IsHadamard) (i) (s : Finset (Fin n)) :
    dot H i i s = s.card := by simp [dot,fun p => (signs h i p).sq]

def side (H : Mat n) (i j : Fin n) (s : ℤ) :=
  univ.filter fun p => H i p * H j p = s

@[simp] theorem mem_side {s : ℤ} : p ∈ side H i j s ↔ H i p * H j p = s := by simp [side]

theorem constant_on_side (h : H.IsHadamard) (g : Y.IsHadamard) (ij : i ≠ j)
    (sub : rows H Y ⊆ {i,j}) (hp : p ∈ dif H Y i)
    (eq : H i q * H j q = H i p * H j p) : q ∈ dif H Y i := by
  have a := project_on h g _ sub i p
  have b := project_on h g _ sub i q
  by_contra bad
  simp only [sum_insert (by simpa using ij : i ∉ ({j} : Finset _)),sum_singleton,
    (signs h i p).sq, (signs h i q).sq,eq,ite_eq_left hp,ite_eq_right bad] at a b
  have := p.isLt
  omega

theorem Sign.neg {s : ℤ} (hs : Sign s) : Sign (-s) := by unfold Sign at *; omega

theorem three_rows (h : H.IsHadamard) (g : Y.IsHadamard) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (sub : rows H Y ⊆ {i,j,k}) (hi : i ∈ rows H Y) :
    n ≤ 2 * (dif H Y i).card := by
  obtain ⟨p,hp⟩ := mem_rows.mp hi
  have e := quarter h ij ik jk ((signs h i p).mul (signs h j p)).neg
    ((signs h i p).mul (signs h k p)).neg
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < _ from
    Nat.pos_of_mul_pos_left (e.symm ▸ (show 0 < n from Nat.zero_lt_of_lt p.isLt)))
  obtain ⟨a,b⟩ := (mem_filter.mp hq).2
  have u := project_on h g _ sub i p
  have v := project_on h g _ sub i q
  simp only [sum_insert (by simp [ij,ik] : i ∉ ({j,k} : Finset _)),
    sum_insert (by simpa using jk : j ∉ ({k} : Finset _)),sum_singleton, self_dot h,
    (signs h i p).sq, (signs h i q).sq,one_mul,a,b,neg_mul,ite_eq_left hp] at u v
  split at v <;> omega

end Switch
