import Young.Blocks
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

open Matrix Finset
namespace Young.Scalar

abbrev Color (d : ℕ) := Fin d → ZMod 2
abbrev Axis (d : ℕ) := {w : Color d // w ≠ 0}
abbrev Vertex (d : ℕ) := Axis d → ZMod 2

variable {d : ℕ}

noncomputable def color (v : Vertex d) : Color d :=
  ∑ i, v i • i.val

def neighbor (v : Vertex d) : Option (Axis d) → Vertex d
  | none => v
  | some i => v + Pi.single i 1

def offset : Option (Axis d) → Color d
  | none => 0
  | some i => i.val

theorem color_neighbor (v : Vertex d) (i : Option (Axis d)) :
    color (neighbor v i) = color v + offset i := by
  cases i with
  | none => simp [neighbor,offset]
  | some i =>
    simp [neighbor,color,offset,add_smul,sum_add_distrib,Pi.single_apply,ite_smul]

theorem offset_bijective : Function.Bijective (offset (d := d)) := by
  constructor
  · rintro (_|i) (_|j) h
    · rfl
    · exact (j.property h.symm).elim
    · exact (i.property h).elim
    · exact congrArg some (Subtype.ext h)
  · intro w
    by_cases h : w = 0
    · exact ⟨none,h.symm⟩
    · exact ⟨some ⟨w,h⟩,rfl⟩

theorem all_colors (v : Vertex d) : Function.Bijective (fun i => color (neighbor v i)) := by
  simp_rw [color_neighbor]
  exact (Equiv.addLeft (color v)).bijective.comp offset_bijective

theorem all_labels {n : ℕ} (v : Vertex d) :
    Function.Bijective (fun p : Option (Axis d) × Fin n => (color (neighbor v p.1),p.2)) :=
  Function.Bijective.prodMap (all_colors v) Function.bijective_id

variable {R ι : Type} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι]

def double (M : Matrix ι ι R) (f : R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks M (f • 1) (-(star f • 1)) Mᴴ

theorem double_gram (M : Matrix ι ι R) (f c : R)
    (left : M * Mᴴ = c • 1) (right : Mᴴ * M = c • 1) :
    double M f * (double M f)ᴴ = (c + f*star f) • 1 ∧
    (double M f)ᴴ * double M f = (c + f*star f) • 1 := by
  simp only [and_self,double,fromBlocks_conjTranspose,conjTranspose_conjTranspose,
    conjTranspose_neg,conjTranspose_smul,conjTranspose_one,star_star,fromBlocks_multiply,
    mul_neg,neg_mul,neg_neg,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    left,right,smul_smul,neg_add_cancel,add_neg_cancel,← fromBlocks_one,fromBlocks_smul,
    smul_zero,← add_smul,mul_comm (star f) f,add_comm (f*star f) c]

end Young.Scalar
