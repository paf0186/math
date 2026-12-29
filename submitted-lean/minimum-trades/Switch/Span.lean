module

public import Switch.Binary

@[expose] public section
open Matrix Finset
namespace Switch.Binary
variable {n : ℕ} {H Y Z : Mat n} {a i j k p q : Fin n}

variable {M N : Bin n}

def Good (H : Mat n) (a : Fin n) (M : Bin n) :=
  (∀ i, ∑ k, D M i a k = 0) ∧ ∀ i j, form H a M i j = form H a M j i

def good (H : Mat n) (a : Fin n) : Submodule F (Bin n) where
  carrier := {M | Good H a M}
  zero_mem' := by simp [Good,form,D]
  add_mem' := by
    intro M N m v
    change Good H a M at m
    change Good H a N at v
    constructor
    · intro i
      simp only [D_add,Pi.add_apply,sum_add_distrib,m.1,v.1,add_zero]
    · intro i j
      simp only [form,D_add,add_dotProduct]
      exact congrArg₂ (· + ·) (m.2 i j) (v.2 i j)
  smul_mem' := by
    intro c M m
    rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) c with rfl|rfl
    · simp [Good,form,D]
    · simpa using m

def rects (H : Mat n) : Set (Bin n) := {M | ∃ Y, Y.IsHadamard ∧ diff H Y = M ∧
  ∃ v, ∀ i, M i = 0 ∨ M i = v}
def span (H : Mat n) := Submodule.span F (rects H)

theorem diff_even (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4) (i a) :
    ∑ k, D (diff H Y) i a k = 0 := by
  simp only [diff,D_add,Pi.add_apply,sum_add_distrib,D_even h hn,D_even g hn,add_zero]

theorem diff_good (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4) :
    Good H a (diff H Y) ↔ ∀ i j, D (diff H Y) i a ⬝ᵥ D (diff H Y) j a = 0 := by
  have iff : ∀ x y : F, x = y ↔ x+y = 0 := by decide
  unfold Good
  rw [and_iff_right (fun i => diff_even h g hn i a)]
  simp_rw [defect h g hn,← iff]

theorem span_good (h : H.IsHadamard) (hn : n % 8 = 4) (a) : span H ≤ good H a := by
  apply Submodule.span_le.mpr
  rintro M ⟨Y,g,rfl,v,hv⟩
  apply (diff_good h g hn).mpr
  have either (i) : D (diff H Y) i a = 0 ∨ D (diff H Y) i a = v := by
    rcases hv i with x|x <;> rcases hv a with y|y <;> simp [D,x,y]
  intro i j
  rcases either i with x|x
  · rw [x,zero_dotProduct]
  rcases either j with y|y
  · rw [y,dotProduct_zero]
  rw [y,← x,square_sum,diff_even h g hn]

def row (i : Fin n) : Bin n := fun k _ => if k = i then 1 else 0
def col (i : Fin n) : Bin n := fun _ k => if k = i then 1 else 0
def swap (H : Mat n) (i j : Fin n) : Bin n :=
  fun k => if k = i ∨ k = j then D (enc H) i j else 0
def basic (H : Mat n) : Set (Bin n) := {M | (∃ i, M = row i) ∨ (∃ j, M = col j) ∨
  ∃ i j, i ≠ j ∧ M = swap H i j}
def gen (H : Mat n) := Submodule.span F (basic H)

theorem flip_diff (h : H.IsHadamard) (i) : diff H (flip H i) = row i := by
  ext k u
  rw [diff_apply (signs h) (signs (flip_ok h i))]
  by_cases e : k = i
  · subst k
    rcases signs h i u with t|t <;> simp [flip,t,row]
  · simp [flip,e,row]

theorem swap_rect (h : H.IsHadamard) (ij : i ≠ j) : swap H i j ∈ rects H := by
  let Y : Mat n := Matrix.of fun k u =>
    if k = i then H j u else if k = j then H i u else H k u
  have sy : Signs Y := by
    intro k u
    simp only [Y,of_apply]
    split
    · exact signs h j u
    · split
      · exact signs h i u
      · exact signs h k u
  have ex : Exchange H Y := ⟨i,j,ij,⟨1,.inl rfl,by simp [Y]⟩,
    ⟨1,.inl rfl,by simp [Y,Ne.symm ij]⟩,fun k x y => by simp [Y,x,y]⟩
  refine ⟨Y,(exchange_ok h sy ex).1,?_,D (enc H) i j,fun k => ?_⟩
  · ext k u
    by_cases ki : k = i
    · simp [diff,enc,swap,Y,D,ki]
    by_cases kj : k = j
    · simp [diff,enc,swap,Y,D,kj,Ne.symm ij,add_comm]
    · simp [diff,enc,swap,Y,ki,kj]
  · unfold swap
    split <;> simp

theorem gen_span (h : H.IsHadamard) : gen H ≤ span H := by
  apply Submodule.span_mono
  rintro M (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,j,ij,rfl⟩)
  · refine ⟨_,flip_ok h i,flip_diff h i,fun _ => 1,fun k => ?_⟩
    by_cases e : k = i <;> simp [row,e,funext_iff]
  · refine ⟨_,(flip_ok h.transpose i).transpose,?_,fun k => if k = i then 1 else 0,
      fun _ => .inr rfl⟩
    exact funext fun k => funext fun p => congrFun (congrFun (flip_diff h.transpose i) p) k
  · exact swap_rect h ij

theorem row_gen (H : Mat n) (i) : row i ∈ gen H :=
  Submodule.subset_span (s := basic H) (.inl ⟨i,rfl⟩)
theorem col_gen (H : Mat n) (i) : col i ∈ gen H :=
  Submodule.subset_span (s := basic H) (.inr (.inl ⟨i,rfl⟩))
theorem swap_gen (H : Mat n) (ij : i ≠ j) : swap H i j ∈ gen H :=
  Submodule.subset_span (s := basic H) (.inr (.inr ⟨i,j,ij,rfl⟩))

end Switch.Binary
