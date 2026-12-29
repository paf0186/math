module

public import Switch.Basis

@[expose] public section
open Matrix Finset
namespace Switch.Binary
variable {n : ℕ} {H Y Z : Mat n} {a i j k p q : Fin n}

def transpose (M : Bin n) : Bin n := fun i j => M j i

theorem rect_transpose {M : Bin n} (m : M ∈ rects H) : transpose M ∈ rects Hᵀ := by
  obtain ⟨Y,g,rfl,v,rows⟩ := m
  let u := fun i => if diff H Y i = 0 then (0 : F) else 1
  refine ⟨Yᵀ,g.transpose,rfl,u,fun j => ?_⟩
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (v j) with a|a
  · left
    ext i
    rcases rows i with e|e <;> simp [transpose,e,a]
  · right
    ext i
    by_cases b : diff H Y i = 0
    · simp [transpose,u,b]
    · have eq := (rows i).resolve_left b
      simp only [transpose,u,ite_eq_right b,eq,a]

theorem span_transpose {M : Bin n} (m : M ∈ span H) : transpose M ∈ span Hᵀ := by
  induction m using Submodule.span_induction with
  | mem M e => exact Submodule.subset_span (rect_transpose e)
  | zero => exact (span Hᵀ).zero_mem
  | add M N _ _ hm hn => exact (span Hᵀ).add_mem hm hn
  | smul c M _ hm => exact (span Hᵀ).smul_mem c hm

theorem rect_span (h : H.IsHadamard) (g : Y.IsHadamard) (r : Rectangle H Y) :
    diff H Y ∈ span H := by
  obtain ⟨R,C,_,_,d⟩ := r
  apply Submodule.subset_span
  refine ⟨Y,g,rfl,fun p => if p ∈ C then 1 else 0,fun i => ?_⟩
  by_cases hi : i ∈ R
  · right
    ext p
    simp [diff_apply (signs h) (signs g),d,hi]
  · left
    ext p
    simp [diff_apply (signs h) (signs g),d,hi]

theorem bit_mul {x y : ℤ} (a : Sign x) (b : Sign y) : bit (x*y) = bit x + bit y := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp [bit]

theorem exchange_span (h : H.IsHadamard) (r : Exchange H Y) : diff H Y ∈ span H := by
  obtain ⟨i,j,ij,⟨s,hs,x⟩,⟨t,ht,y⟩,out⟩ := r
  have eq : diff H Y = swap H i j + bit s • row i + bit t • row j := by
    ext k u
    by_cases ki : k = i
    · subst k
      simp [diff,enc,swap,D,row,ij,x,bit_mul hs (signs h j u),add_comm,add_left_comm]
    by_cases kj : k = j
    · subst k
      simp [diff,enc,swap,D,row,ki,y,bit_mul ht (signs h i u),add_comm,add_assoc]
    · simp [diff,enc,swap,row,ki,kj,out k ki kj]
  rw [eq]
  exact gen_span h ((gen H).add_mem ((gen H).add_mem (swap_gen H ij)
    ((gen H).smul_mem _ (row_gen _ _))) ((gen H).smul_mem _ (row_gen _ _)))

theorem diag_out (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4)
    (d : Diagonal H Y) : diff H Y ∉ span H := by
  obtain ⟨f,eq,_⟩ := d
  obtain ⟨a,i,j,_,_,_,ai,aj,ij⟩ := two_lt_card_iff.mp
    (show 2 < (univ : Finset (Fin n)).card by simp; omega)
  have cell (x y) : diff H Y x y = if y = f x then 1 else 0 := by
    simp only [diff_apply (signs h) (signs g),← mem_dif,eq,mem_singleton]
  have dot (x y) : diff H Y x ⬝ᵥ diff H Y y = if x = y then 1 else 0 := by
    simp [dotProduct,cell,f.injective.eq_iff,eq_comm]
  intro m
  have hz := (criterion h g hn a).mp m i j
  unfold D at hz
  simp [add_dotProduct,dotProduct_add,dot,ij,Ne.symm ai,aj] at hz

theorem minimum_span (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4)
    (he : dist H Y = n) : diff H Y ∈ span H ↔ ¬ Diagonal H Y := by
  refine ⟨fun m d => diag_out h g hn d m,fun nd => ?_⟩
  rcases (minimum_iff h (signs g) hn).mp ⟨g,he⟩ with r|r|r|r
  · exact rect_span h g r
  · exact exchange_span h r
  · have := span_transpose (exchange_span h.transpose r)
    rw [transpose_transpose] at this
    exact this
  · contradiction

def cycle (H : Mat n) (a i j : Fin n) : Mat n :=
  Matrix.of fun k u => H (Equiv.swap a i (Equiv.swap i j k)) u

theorem cycle_out (h : H.IsHadamard) (hn : n % 8 = 4) (ai : a ≠ i)
    (aj : a ≠ j) (ij : i ≠ j) :
    (cycle H a i j).IsHadamard ∧ diff H (cycle H a i j) ∉ span H := by
  let Y := cycle H a i j
  have g : Y.IsHadamard := by
    apply had_of_dot (fun _ _ => signs h _ _)
    intro x y ne
    exact (dot_univ h _ _).trans (ite_eq_right
      ((Equiv.swap a i).injective.ne ((Equiv.swap i j).injective.ne ne)))
  refine ⟨g,fun m => ?_⟩
  have hz := (criterion h g hn a).mp m i j
  have aa : enc Y a = enc H i := by ext; simp [Y,cycle,enc,Equiv.swap_apply_of_ne_of_ne ai aj]
  have ii : enc Y i = enc H j := by
    ext; simp [Y,cycle,enc,Equiv.swap_apply_of_ne_of_ne (Ne.symm aj) (Ne.symm ij)]
  have jj : enc Y j = enc H a := by ext; simp [Y,cycle,enc]
  have x : D (diff H Y) i a = D (enc H) j a := by
    simp only [D,diff,Pi.add_apply,ii,aa]
    rw [add_comm (enc H a),add_add_add_comm,twice_vec,zero_add]
  have y : D (diff H Y) j a = D (enc H) j i := by
    simp only [D,diff,Pi.add_apply,jj,aa]
    rw [add_assoc,← add_assoc (enc H a),twice_vec,zero_add]
  rw [x,y,show D (enc H) j a = D (enc H) a j by rw [D,D,add_comm],
    show D (enc H) j i = D (enc H) i j by rw [D,D,add_comm],gram h hn aj ij ai] at hz
  exact one_ne_zero hz

end Switch.Binary
