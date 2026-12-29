module

public import Switch.Project

@[expose] public section
open Matrix Finset
namespace Switch
variable {n : ℕ} {H Y Z : Mat n} {i j k p q : Fin n}

abbrev Mask (n : ℕ) := Fin n → Finset (Fin n)
def holes (S : Mask n) := ∑ i, (S i).card
def tr (S : Mask n) : Mask n := fun p => univ.filter fun i => p ∈ S i
def vary (H Y Z : Mat n) : Mask n := fun i => dif H Y i ∪ dif H Z i

variable {S T : Mask n}

@[simp] theorem mem_tr : i ∈ tr S p ↔ p ∈ S i := by simp [tr]
@[simp] theorem tr_tr (S : Mask n) : tr (tr S) = S := by ext; simp
@[simp] theorem tr_vary (H Y Z : Mat n) : tr (vary H Y Z) = vary Hᵀ Yᵀ Zᵀ := by
  ext; simp [vary]

@[simp] theorem holes_tr (S : Mask n) : holes (tr S) = holes S := by
  have count (T : Mask n) :
      holes T = ∑ i, ∑ j, if j ∈ T i then (1 : ℕ) else 0 := by simp [holes]
  rw [count,count,sum_comm]
  simp only [mem_tr]

theorem holes_mono (sub : ∀ i, S i ⊆ T i) : holes S ≤ holes T :=
  sum_le_sum fun i _ => card_le_card (sub i)

theorem holes_eq (sub : ∀ i, S i ⊆ T i) (he : holes S = holes T) : S = T := by
  funext i
  exact eq_of_subset_of_card_le (sub i)
    ((sum_eq_sum_iff_of_le (s := univ) (fun j _ => card_le_card (sub j))).mp he i
      (mem_univ i)).ge

structure Fits (H : Mat n) (S : Mask n) (Y : Mat n) : Prop where
  had : Y.IsHadamard
  sub : ∀ i, dif H Y i ⊆ S i

theorem Fits.self (h : H.IsHadamard) (S : Mask n) : Fits H S H :=
  ⟨h,by simp [dif]⟩

theorem Fits.rebase (a : Fits H S Y) (b : Fits H S Z) : Fits Y S Z := by
  refine ⟨b.had,fun i p hp => ?_⟩
  by_cases e : H i p = Y i p
  · exact b.sub i (mem_dif.mpr (by rw [e]; exact mem_dif.mp hp))
  · exact a.sub i (mem_dif.mpr e)

theorem Fits.transpose (a : Fits H S Y) : Fits Hᵀ (tr S) Yᵀ :=
  ⟨a.had.transpose,fun i j h => mem_tr.mpr (a.sub j ((col_flip H Y i j).mp h))⟩

theorem vary_sub (a : Fits H S Y) (b : Fits H S Z) (i) : vary H Y Z i ⊆ S i :=
  union_subset (a.sub i) (b.sub i)

theorem vary_size (h : H.IsHadamard) (g : Y.IsHadamard) (f : Z.IsHadamard) :
    2 * holes (vary H Y Z) = dist H Y + dist H Z + dist Y Z := by
  unfold holes dist vary
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := dif_count_triangle (signs h) (signs g) (signs f) i
  have := card_union_add_card_inter (dif H Y i) (dif H Z i)
  omega

theorem Triangle.size (t : Triangle H Y Z) : 2 * holes (vary H Y Z) = 3 * n := by
  rw [vary_size t.h t.g t.f,t.xy,t.xz,t.yz]
  omega

theorem three_bound (h : H.IsHadamard) (a : Fits H S Y) (b : Fits H S Z)
    (xy : H ≠ Y) (xz : H ≠ Z) (yz : Y ≠ Z) : 3 * n ≤ 2 * holes S := by
  have := holes_mono (vary_sub a b)
  have := vary_size h a.had b.had
  have := distance h a.had xy
  have := distance h b.had xz
  have := distance a.had b.had yz
  omega

theorem tight (h : H.IsHadamard) (a : Fits H S Y) (b : Fits H S Z)
    (xy : H ≠ Y) (xz : H ≠ Z) (yz : Y ≠ Z) (hn : n % 8 = 4) (big : 8 ≤ n)
    (size : 2 * holes S = 3 * n) : Triangle H Y Z ∧ vary H Y Z = S := by
  have := holes_mono (vary_sub a b)
  have := vary_size h a.had b.had
  have := distance h a.had xy
  have := distance h b.had xz
  have := distance a.had b.had yz
  exact ⟨⟨h,a.had,b.had,by omega,by omega,by omega,hn,big⟩,holes_eq (vary_sub a b) (by omega)⟩

end Switch
