module

public import Switch.Shape

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y : Mat n} {i j : Fin n}

/-- The rows agree up to sign throughout the specified rectangle. -/
def Rectangle (H Y : Mat n) : Prop :=
  ∃ R C : Finset (Fin n), R.card * C.card = n ∧
    (∀ i ∈ R, ∀ j ∈ R, Flat H i j C) ∧
    ∀ i j, H i j ≠ Y i j ↔ i ∈ R ∧ j ∈ C

def CopyRow (H Y : Mat n) (i j : Fin n) : Prop :=
  ∃ s : ℤ, Sign s ∧ ∀ k, Y i k = s * H j k

def Exchange (H Y : Mat n) : Prop :=
  ∃ i j, i ≠ j ∧ CopyRow H Y i j ∧ CopyRow H Y j i ∧
    ∀ k, k ≠ i → k ≠ j → ∀ p, Y k p = H k p

/-- Put p(i) in position i, then sign the rows to give diagonal one. -/
def Diagonal (H Y : Mat n) : Prop :=
  ∃ p : Equiv.Perm (Fin n), (∀ i, dif H Y i = {p i}) ∧
    ∀ i j, i ≠ j → H i (p i) * H j (p i) = -(H i (p j) * H j (p j))

def MinimumForm (H Y : Mat n) : Prop :=
  Rectangle H Y ∨ Exchange H Y ∨ Exchange Hᵀ Yᵀ ∨ Diagonal H Y

theorem rect_of_constant (h : H.IsHadamard) (g : Y.IsHadamard)
    (hn : 0 < n) (he : dist H Y = n)
    (hc : ∀ i ∈ rows H Y, dif H Y i = rows Hᵀ Yᵀ) : Rectangle H Y := by
  obtain ⟨i,hi⟩ : (rows H Y).Nonempty := by
    by_contra! hz
    have := sum_rows H Y
    simp [hz, he] at this
    omega
  refine ⟨rows H Y, rows Hᵀ Yᵀ, ?_, ?_, ?_⟩
  · rw [← hc i hi, exact_row h g he hi]
  · intro u hu v hv
    rw [← hc i hi]
    exact strip_flat h g he hu hv hi
  · intro u v
    rw [← mem_dif]
    exact ⟨fun a => ⟨row_mem a, col_mem a⟩, fun a => by rw [hc u a.1]; exact a.2⟩

theorem rectangle_transpose (h : H.IsHadamard) (a : Rectangle Hᵀ Yᵀ) : Rectangle H Y := by
  obtain ⟨C,R,area,flat,d⟩ := a
  refine ⟨R,C, by rw [mul_comm, area], ?_, fun i j => (d j i).trans and_comm⟩
  intro i hi j hj p hp q hq
  have t := flat p hp q hq i hi j hj
  simp only [transpose_apply] at t
  rcases signs h i p with a|a <;> rcases signs h i q with b|b <;>
    rcases signs h j p with c|c <;> rcases signs h j q with d|d <;>
    simp [a,b,c,d] at t ⊢

theorem half (h : H.IsHadamard) (hij : i ≠ j) {s : ℤ} (hs : Sign s) :
    2 * (univ.filter fun k => H i k * H j k = s).card = n := by
  have hz := dot_univ h i j
  rw [ite_eq_right hij, dot_count h, card_univ, Fintype.card_fin] at hz
  rcases hs with rfl|rfl
  · have same : (univ.filter fun k => H i k * H j k = 1) =
        (univ.filter fun k => ¬ H i k * H j k = -1) := by
      ext k
      rcases (signs h i k).mul (signs h j k) with hh|hh <;> simp [hh]
    rw [same]
    have hc := card_filter_add_card_filter_not (s := univ) fun k => H i k * H j k = -1
    rw [card_univ, Fintype.card_fin] at hc
    omega
  · omega

theorem copy_of_pair (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : dist H Y = n) (hr : (rows H Y).card = 2)
    (hi : i ∈ rows H Y) (hj : j ∈ rows H Y) (hij : i ≠ j) : CopyRow H Y i j := by
  obtain ⟨p, hp⟩ := mem_rows.mp hi
  let s := H i p * H j p
  have hs : Sign s := (signs h i p).mul (signs h j p)
  have hn := half h hij hs
  have hki := exact_row h g he hi
  rw [hr] at hki
  have hd : dif H Y i = univ.filter (fun k => H i k * H j k = s) := by
    apply eq_of_subset_of_card_le _ (by omega)
    exact fun k hk => mem_filter.mpr ⟨mem_univ _, saturated h g (exact_row h g he hi) hj k hk p hp⟩
  refine ⟨-s, by rcases hs with a|a <;> simp [Sign,a], fun k => ?_⟩
  have ha : H i k ≠ Y i k ↔ H i k * H j k = s := by
    rw [← mem_dif, hd, mem_filter, and_iff_right (mem_univ k)]
  rcases signs h i k with a|a <;> rcases signs h j k with b|b <;>
    rcases signs g i k with c|c <;> rcases hs with d|d <;> simp [a,b,c,d] at ha ⊢

theorem one_full (h : H.IsHadamard) (g : Y.IsHadamard)
    (hn : n % 8 = 4) (he : dist H Y = n) (hr : rows H Y ≠ univ)
    (hc : rows Hᵀ Yᵀ = univ) : Rectangle H Y ∨ Exchange H Y := by
  by_cases hex : ∃ i ∈ rows H Y, ∃ j ∈ rows H Y, i ≠ j
  · obtain ⟨i,hi,j,hj,hij⟩ := hex
    have two := fun k hk => at_most_two h g hn he hr hc hi hj hij (k := k) hk
    have r : rows H Y = {i,j} := by
      ext k
      simp only [mem_insert, mem_singleton]
      exact ⟨two k, by rintro (rfl|rfl) <;> assumption⟩
    have rc : (rows H Y).card = 2 := by simp [r,hij]
    refine Or.inr ⟨i,j,hij,copy_of_pair h g he rc hi hj hij,
      copy_of_pair h g he rc hj hi (Ne.symm hij), ?_⟩
    exact fun k a b => outside (by rw [r]; simp [a,b])
  · left
    apply rect_of_constant h g (by omega) he
    intro i hi
    apply Subset.antisymm (fun _ hk => col_mem hk)
    intro p hp
    obtain ⟨j,hj⟩ := mem_rows.mp hp
    have hj' : p ∈ dif H Y j := by simpa using hj
    have : i = j := by by_contra ne; exact hex ⟨i,hi,j,row_mem hj',ne⟩
    exact this.symm ▸ hj'

end Switch
