module

public import Switch.Kernel

@[expose] public section
open Matrix Finset
namespace Switch.Binary
variable {n : ℕ} {H Y Z : Mat n} {a i j k p q : Fin n}

def pairs (a : Fin n) := ((univ.erase a).offDiag).filter fun e => e.1 < e.2
abbrev Slots (a : Fin n) := Fin n ⊕ (↥(univ.erase a) ⊕ ↥(pairs a))

theorem in_pairs {e : Fin n × Fin n} :
    e ∈ pairs a ↔ e.1 ≠ a ∧ e.2 ≠ a ∧ e.1 < e.2 := by
  simp [pairs]
  grind

def code (H : Mat n) (a : Fin n) : Bin n →ₗ[F] (Slots a → F) where
  toFun M := Sum.elim (M a) (Sum.elim (fun i => M i.val a + M a a)
    (fun e => form H a M e.val.1 e.val.2))
  map_add' M N := by
    funext d
    rcases d with i | i | e
    · rfl
    · simp only [Sum.elim_inl,Sum.elim_inr,Pi.add_apply]
      ac_rfl
    · simp [form,D_add,add_dotProduct]
  map_smul' c M := by
    rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) c with rfl|rfl
    · funext d
      rcases d with i | i | e <;> simp [form,D]
    · simp

theorem code_inj (h : H.IsHadamard) (hn : n % 8 = 4) (a) {M N : Bin n}
    (m : M ∈ good H a) (v : N ∈ good H a) (eq : code H a M = code H a N) : M = N := by
  have t : code H a (M+N) = 0 := by
    rw [map_add,eq]
    ext d
    simp
  have z := kernel h hn (show Good H a (M+N) from (good H a).add_mem m v)
    (fun k => congrFun t (.inl k))
    (fun i ia => congrFun t (.inr (.inl ⟨i,mem_erase.mpr ⟨ia,mem_univ _⟩⟩)))
    (fun i j ia ja ij => congrFun t (.inr (.inr ⟨(i,j),in_pairs.mpr ⟨ia,ja,ij⟩⟩)))
  exact add_right_cancel (z.trans (twice_bin N).symm)

theorem form_row (h : H.IsHadamard) (hn : n % 8 = 4) (a i p q) :
    form H a (row i) p q = 0 := by
  unfold form D row
  simp only [Pi.add_apply, dotProduct,← mul_sum]
  rw [show ∑ k, (enc H q k + enc H a k) = 0 from D_even h hn q a,mul_zero]

theorem form_col (H : Mat n) (a i p q) : form H a (col i) p q = 0 := by
  have e : D (col i) p a = 0 := twice_vec _
  rw [form,e,zero_dotProduct]

theorem swap_dot (h : H.IsHadamard) (hn : n % 8 = 4) (ia : i ≠ a) (ja : j ≠ a)
    (ij : i ≠ j) (qa : q ≠ a) :
    D (enc H) i j ⬝ᵥ D (enc H) q a = if q = i ∨ q = j then 1 else 0 := by
  have e : D (enc H) i j = D (enc H) i a + D (enc H) j a := by
    unfold D
    rw [add_add_add_comm,twice_vec,add_zero]
  rw [e,add_dotProduct]
  by_cases qi : q = i
  · subst q
    rw [square_sum,D_even h hn,gram h hn ja ia (Ne.symm ij)]
    simp
  by_cases qj : q = j
  · subst q
    rw [square_sum,D_even h hn,gram h hn ia ja ij]
    simp
  rw [gram h hn ia qa (Ne.symm qi),gram h hn ja qa (Ne.symm qj)]
  simp [qi,qj]

theorem form_swap (h : H.IsHadamard) (hn : n % 8 = 4) (ia : i ≠ a) (ja : j ≠ a)
    (ij : i < j) (qa : q ≠ a) (pq : p < q) :
    form H a (swap H i j) p q = if (p,q) = (i,j) then 1 else 0 := by
  unfold form
  rw [show D (swap H i j) p a = swap H i j p by simp [D,swap,Ne.symm ia,Ne.symm ja]]
  unfold swap
  split
  · rw [swap_dot h hn ia ja ij.ne qa]
    split_ifs <;> grind
  · rw [zero_dotProduct]
    split <;> grind

def edge (H : Mat n) (a i j : Fin n) : Bin n :=
  swap H i j + D (enc H) i j a • (row i + row j)

theorem edge_at (H : Mat n) (a i j k) (ij : i ≠ j) : edge H a i j k a = 0 := by
  by_cases e : k = i
  · simp [edge,e,swap,row,ij]
  by_cases f : k = j
  · simp [edge,f,swap,row,Ne.symm ij]
  · simp [edge,swap,row,e,f]

theorem form_edge (h : H.IsHadamard) (hn : n % 8 = 4) (ia : i ≠ a) (ja : j ≠ a)
    (ij : i < j) (qa : q ≠ a) (pq : p < q) :
    form H a (edge H a i j) p q = if (p,q) = (i,j) then 1 else 0 := by
  rw [← form_swap h hn ia ja ij qa pq]
  have add (M N : Bin n) : form H a (M+N) p q = form H a M p q + form H a N p q := by
    simp [form,D_add,add_dotProduct]
  unfold edge
  rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) (D (enc H) i j a) with e|e
  · rw [e,zero_smul,add_zero]
  · rw [e,one_smul,add,add,form_row h hn,form_row h hn,add_zero,add_zero]

end Switch.Binary
