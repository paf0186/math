module

public import Switch.Four

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j k p q : Fin n}

variable {S : Mask n} {s t : ℤ} {u v : Fin n}

theorem full_unique (h : H.IsHadamard) (ij : i ≠ j) (hs : Sign s)
    (e : pattern H i j s k = univ) : k = i := by
  by_contra ki
  by_cases kj : k = j
  · subst k
    have hc := half h (Ne.symm ij) hs
    have he := congrArg Finset.card e
    simp [pattern,ki,side] at he
    have := j.isLt
    omega
  · have a : i ∈ pattern H i j s k := by rw [e]; simp
    simp [pattern,ki,kj] at a

theorem pattern_unique (h : H.IsHadamard) (ij : i ≠ j) (uv : u ≠ v)
    (hs : Sign s) (ht : Sign t) (e : pattern H i j s = pattern H u v t) :
    i = u ∧ j = v ∧ s = t := by
  have iu := full_unique h uv ht (k := i) (by rw [← e]; simp [pattern])
  subst u
  obtain ⟨p,hp⟩ := side_point h (Ne.symm ij) hs
  have a : p ∈ pattern H i v t j := by rw [← e]; simp [pattern,Ne.symm ij,hp]
  by_cases jv : j = v
  · subst v
    simp [pattern,Ne.symm ij,hp] at a
    exact ⟨rfl,rfl,a⟩
  · simp [pattern,Ne.symm ij,jv] at a

def params (n : ℕ) := (univ : Finset (Fin n)).offDiag ×ˢ ({1,-1} : Finset ℤ)
def rowMasks (H : Mat n) : Finset (Mask n) :=
  (params n).image fun a => pattern H a.1.1 a.1.2 a.2

@[simp] theorem mem_params {x : (Fin n × Fin n) × ℤ} :
    x ∈ params n ↔ x.1.1 ≠ x.1.2 ∧ Sign x.2 := by
  simp [params,Sign]

@[simp] theorem mem_rowMasks : S ∈ rowMasks H ↔ RowPattern H S := by
  simp only [rowMasks,mem_image,mem_params]
  constructor
  · rintro ⟨⟨⟨i,j⟩,s⟩,⟨ij,hs⟩,e⟩
    exact ⟨i,j,s,ij,hs,e.symm⟩
  · rintro ⟨i,j,s,ij,hs,e⟩
    exact ⟨((i,j),s),⟨ij,hs⟩,e.symm⟩

theorem count_rows (h : H.IsHadamard) :
    (rowMasks H).card = (n * n - n) * 2 := by
  unfold rowMasks
  rw [card_image_of_injOn]
  · simp [params]
  · intro x hx y hy e
    obtain ⟨a,b⟩ := mem_params.mp hx
    obtain ⟨c,d⟩ := mem_params.mp hy
    obtain ⟨ij,uv,st⟩ := pattern_unique h a c b d e
    exact Prod.ext (Prod.ext ij uv) st

def masks (H : Mat n) := rowMasks H ∪ (rowMasks Hᵀ).image tr

@[simp] theorem mem_masks : S ∈ masks H ↔ Pattern H S := by
  simp only [masks,mem_union,mem_rowMasks,mem_image,Pattern]
  refine or_congr_right  ⟨?_,fun a => ⟨tr S,a,tr_tr S⟩⟩
  rintro ⟨T,a,rfl⟩
  rwa [tr_tr]

theorem distinct_directions (big : 8 ≤ n) (a : RowPattern H S) (b : RowPattern Hᵀ (tr S)) :
    False := by
  obtain ⟨i,j,s,_,_,rfl⟩ := a
  obtain ⟨u,v,t,_,_,eq⟩ := b
  have sub : (univ : Finset (Fin n)) ⊆ {u,v} := by
    intro k _
    have hh : i ∈ tr (pattern H i j s) k := by simp [pattern]
    rw [eq] at hh
    by_contra bad
    simp only [mem_insert,mem_singleton,not_or] at bad
    simp [pattern,bad.1,bad.2] at hh
  have le := (card_le_card sub).trans (card_insert_le u {v})
  simp at le
  omega

theorem count_masks (h : H.IsHadamard) (big : 8 ≤ n) :
    (masks H).card = 8 * n.choose 2 := by
  have disj : Disjoint (rowMasks H) ((rowMasks Hᵀ).image tr) := by
    rw [disjoint_left]
    intro T ht hu
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hu
    exact distinct_directions big (mem_rowMasks.mp ht) (by rw [tr_tr]; exact mem_rowMasks.mp hU)
  rw [masks,card_union_of_disjoint disj,card_image_of_injective _
    (show Function.Injective (tr (n := n)) from Function.LeftInverse.injective tr_tr),
    count_rows h,count_rows h.transpose]
  have one := Nat.add_one_mul_choose_eq (n-1) 1
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.choose_one_right, Nat.reduceAdd] at one
  rw [Nat.mul_sub,Nat.mul_one] at one
  omega

end Switch
