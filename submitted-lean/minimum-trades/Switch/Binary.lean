module

public import Switch.Five
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
open Matrix Finset
namespace Switch.Binary
variable {n : ℕ} {H Y Z : Mat n} {a i j k p q : Fin n}

abbrev F := ZMod 2
abbrev Vec (n : ℕ) := Fin n → F
abbrev Bin (n : ℕ) := Fin n → Vec n
def bit (x : ℤ) : F := if x = 1 then 0 else 1
def enc (H : Mat n) : Bin n := fun i p => bit (H i p)
def diff (H Y : Mat n) := enc H + enc Y
def D (M : Bin n) (i j : Fin n) := M i + M j
def form (H : Mat n) (a : Fin n) (M : Bin n) (i j : Fin n) : F :=
  D M i a ⬝ᵥ D (enc H) j a

@[simp] theorem twice (x : F) : x + x = 0 := by
  rw [← two_mul,show (2 : F) = 0 by decide,zero_mul]

@[simp] theorem twice_vec (x : Vec n) : x + x = 0 := by ext; simp
@[simp] theorem twice_bin (x : Bin n) : x + x = 0 := by ext; simp
@[simp] theorem D_self (M : Bin n) (i) : D M i i = 0 := twice_vec _
theorem D_add (M N : Bin n) (i j) : D (M+N) i j = D M i j + D N i j := by
  simp only [D,Pi.add_apply]
  ac_rfl
theorem bit_sum {x y : ℤ} (hx : Sign x) (hy : Sign y) :
    bit x + bit y = if x ≠ y then 1 else 0 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [bit]
theorem diff_apply (h : Signs H) (g : Signs Y) (i j) :
    diff H Y i j = if H i j ≠ Y i j then 1 else 0 := bit_sum (h i j) (g i j)

theorem D_entry (h : H.IsHadamard) (i j k) :
    D (enc H) i j k = if H j k * H i k = -1 then 1 else 0 := by
  simp only [D,enc,Pi.add_apply]
  rcases signs h i k with x|x <;> rcases signs h j k with y|y <;> simp [x,y,bit]

theorem D_even (h : H.IsHadamard) (hn : n % 8 = 4) (i j) : ∑ k, D (enc H) i j k = 0 := by
  by_cases ij : i = j
  · simp [ij]
  simp_rw [D_entry h]
  rw [sum_boole]
  have c := half h (Ne.symm ij) (Or.inr rfl)
  rw [ZMod.natCast_eq_zero_iff]
  omega

theorem square_sum (x : Vec n) : x ⬝ᵥ x = ∑ i, x i := by
  have hh : ∀ t : F, t * t = t := by decide
  simp [dotProduct,hh]

theorem gram (h : H.IsHadamard) (hn : n % 8 = 4)
    (ia : i ≠ a) (ja : j ≠ a) (ij : i ≠ j) :
    D (enc H) i a ⬝ᵥ D (enc H) j a = 1 := by
  have prod (k) : D (enc H) i a k * D (enc H) j a k =
      if H a k * H i k = -1 ∧ H a k * H j k = -1 then 1 else 0 := by
    rw [D_entry h,D_entry h]
    split_ifs <;> simp_all
  unfold dotProduct
  simp_rw [prod]
  rw [sum_boole]
  have e := quarter h (Ne.symm ia) (Ne.symm ja) ij (Or.inr rfl) (Or.inr rfl)
  rw [← ZMod.natCast_mod _ 2,show (univ.filter
    (fun k => H a k * H i k = -1 ∧ H a k * H j k = -1)).card % 2 = 1 by omega]
  simp

theorem gram_same (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4) (i j a) :
    D (enc H) i a ⬝ᵥ D (enc H) j a = D (enc Y) i a ⬝ᵥ D (enc Y) j a := by
  by_cases ia : i = a
  · simp [ia]
  by_cases ja : j = a
  · simp [ja]
  by_cases ij : i = j
  · rw [ij,square_sum,square_sum,D_even h hn,D_even g hn]
  rw [gram h hn ia ja ij, gram g hn ia ja ij]

theorem defect (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4) (i j a) :
    D (diff H Y) i a ⬝ᵥ D (diff H Y) j a =
    form H a (diff H Y) i j + form H a (diff H Y) j i := by
  have e : enc Y = diff H Y + enc H := by simp [diff,add_right_comm (enc H)]
  have eq := gram_same h g hn i j a
  rw [e,D_add,D_add,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm (D (enc H) i a) (D (diff H Y) j a)] at eq
  unfold form
  exact (show ∀ a b c d : F, a = b + c + (d + a) → b = c + d by decide) _ _ _ _ eq

end Switch.Binary
