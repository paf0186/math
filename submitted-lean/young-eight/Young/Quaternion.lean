import Young.Blocks
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

open Matrix
namespace Young
namespace Quaternion

abbrev Four := Fin 4

def left {R : Type} [Neg R] (a b c d : R) : Matrix Four Four R :=
  !![a,-b,-c,-d; b,a,-d,c; c,d,a,-b; d,-c,b,a]

def right {R : Type} [Neg R] (a b c d : R) : Matrix Four Four R :=
  !![a,-b,-c,-d; b,a,d,-c; c,-d,a,b; d,c,-b,a]

theorem commute (a b c d e f g h : ℝ) :
    left a b c d * right e f g h = right e f g h * left a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, left, right] <;> ring

def action {R : Type} [Neg R] (side : Bool) (a b c d : R) :=
  if side then left a b c d else right a b c d

theorem signs (side : Bool) {a b c d : ℝ} (ha : a ∈ unitary ℝ)
    (hb : b ∈ unitary ℝ) (hc : c ∈ unitary ℝ) (hd : d ∈ unitary ℝ) (i j : Four) :
    action side a b c d i j ∈ unitary ℝ := by
  have neg {x : ℝ} (hx : x ∈ unitary ℝ) : -x ∈ unitary ℝ := by
    constructor <;> simpa using hx.1
  cases side <;> fin_cases i <;> fin_cases j <;>
    simp [action,left,right] <;> first | assumption | apply neg; assumption

variable {ι : Type} [DecidableEq ι]

noncomputable def family (side : Bool) (A B : Matrix ι ι ℝ) (i j : ι) :=
  action side ((A+1) i j) ((A-1) i j) (B i j) (B i j)

theorem familyCommute {κ : Type} [DecidableEq κ] (A B : Matrix ι ι ℝ)
    (C D : Matrix κ κ ℝ) (i j : ι) (a b : κ) :
    family true A B i j * family false C D a b =
      family false C D a b * family true A B i j := commute ..

theorem familySigns (side : Bool) {A B : Matrix ι ι ℝ} (diag : ∀ i, A i i = 0)
    (off : ∀ i j, i ≠ j → A i j ∈ unitary ℝ) (full : ∀ i j, B i j ∈ unitary ℝ)
    (i j : ι) (a b : Four) : family side A B i j a b ∈ unitary ℝ := by
  apply signs _ _ _ (full _ _) (full _ _)
  · by_cases h : i = j <;> simp [h, diag, off]
  · by_cases h : i = j <;> simp [h, diag, off]
    constructor <;> simp

variable [Fintype ι]

omit [DecidableEq ι] in
private theorem dot (X Y : Matrix ι ι ℝ) (i j : ι) :
    ∑ k, X i k * Y j k = (X * Yᵀ) i j := rfl

omit [DecidableEq ι] in
set_option maxHeartbeats 1600000 in
private theorem gram (side : Bool) (X Y Z : Matrix ι ι ℝ)
    (hxy : X*Yᵀ = Y*Xᵀ) (hxz : X*Zᵀ = Z*Xᵀ) (hyz : Y*Zᵀ = Z*Yᵀ)
    (i j : ι) (a b : Four) :
    ∑ k, ∑ c, action side (X i k) (Y i k) (Z i k) (Z i k) a c *
      action side (X j k) (Y j k) (Z j k) (Z j k) b c =
      if a = b then (X*Xᵀ + Y*Yᵀ + Z*Zᵀ + Z*Zᵀ) i j else 0 := by
  cases side <;> fin_cases a <;> fin_cases b <;>
    simp [action, left, right, Fin.sum_univ_four, Finset.sum_add_distrib,
      dot, hxy, hxz, hyz] <;> ring

theorem familyGram (side : Bool) {A B : Matrix ι ι ℝ} {p : ℝ}
    (sa : Aᵀ = A) (sb : Bᵀ = B) (com : A*B = B*A) (energy : A*A+B*B = p • 1) :
    let M := flatten (family side A B)
    M * Mᵀ = (2*(p+1)) • 1 := by
  have xy : (A+1)*(A-1)ᵀ = (A-1)*(A+1)ᵀ := by
    simp [sa, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]
    abel
  have xz : (A+1)*Bᵀ = B*(A+1)ᵀ := by simp [sa,sb,Matrix.add_mul, Matrix.mul_add,com]
  have yz : (A-1)*Bᵀ = B*(A-1)ᵀ := by simp [sa,sb,Matrix.sub_mul, Matrix.mul_sub,com]
  have total : (A+1)*(A+1)ᵀ + (A-1)*(A-1)ᵀ + B*Bᵀ + B*Bᵀ = (2*(p+1)) • 1 := by
    rw [two_mul, add_smul, add_smul, one_smul, ← energy]
    simp only [transpose_add, transpose_sub, transpose_one, sa, sb, Matrix.add_mul,
      Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  dsimp only
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, flatten, of_apply, family]
  rw [gram side _ _ _ xy xz yz, total]
  by_cases h : a = b <;> simp [h, Matrix.one_apply]

end Quaternion
end Young
