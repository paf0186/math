module

public import TwoPair.Border
import Mathlib.Tactic.Linarith

/-!
# Four negative units of correlation per nonzero shift

The vector of row sums has squared norm four. A linear family of arrays
which gives orthogonal rows at this norm supplies a cap for the border.
-/

@[expose] public section

namespace TwoPair

open Finset
abbrev Vec := Fin 4 → ℤ
def SignVec (s : Vec) := ∀ i, IsSign (s i)

variable {G : Type} [AddCommGroup G] [Fintype G]

structure Defect (f : Fin 4 → G → ℤ) : Prop where
  sign : Signs f
  neg (d : G) : d ≠ 0 → total f d = -4

structure DefectPaired (h : G) (f : Fin 4 → G → ℤ) : Prop extends Defect f where
  masks (i j : Fin 4) : i.val / 2 = j.val / 2 → ∀ x, mask h (f i) x = mask h (f j) x

variable {f : Fin 4 → G → ℤ}

theorem Defect.total [DecidableEq G] (hf : Defect f) (d : G) :
    TwoPair.total f d =
      (if d=0 then 4*((Fintype.card G : ℤ)+1) else 0) - 4 := by
  by_cases h : d=0
  · rw [h, hf.sign.total_zero, ite_eq_left rfl]
    ring
  rw [hf.neg _ h,ite_eq_right h,zero_sub]

theorem Defect.norm (hf : Defect f) : norm4 (sums f) = 4 := by
  classical
  rw [← sum_total]
  simp only [hf.total,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  ring

theorem SignVec.norm {s : Vec} (hs : SignVec s) : norm4 s = 4 := by
  simp [norm4,fun i => (hs i).sq]

theorem Defect.split (hf : Defect f) :
    SignVec (sums f) ∨ ∃ u l, SignVec u ∧ SignVec l ∧ sums f = u+l := by
  have h (i : Fin 4) : sums f i * sums f i ≤ 4 := by
    rw [← hf.norm]
    exact single_le_sum (f := fun j => sums f j * sums f j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
  have hb (i : Fin 4) : -2 ≤ sums f i ∧ sums f i ≤ 2 := by
    have hi := h i
    constructor
    · by_contra! h
      have : sums f i ≤ -3 := by omega
      nlinarith
    · by_contra! h
      have : 3 ≤ sums f i := by omega
      nlinarith
  by_cases he : (Fintype.card G : ℤ) % 2 = 0
  · right
    let u (i : Fin 4) := if sums f i < 0 then (-1:ℤ) else 1
    refine ⟨u,sums f-u,?_,?_, by abel⟩
    · intro i
      unfold u
      split <;> unfold IsSign <;> decide
    · intro i
      have := hf.sign.parity i
      have := hb i
      rw [Pi.sub_apply]
      unfold u IsSign
      split <;> omega
  · left
    intro i
    have := hf.sign.parity i
    have := hb i
    unfold IsSign
    omega

namespace Border

variable {I : Type} [Fintype I] [DecidableEq I]

structure Frame (D : Vec → Array I) : Prop where
  sign : ∀ v, SignVec v → Signed (D v)
  orth : ∀ v, norm4 v = 4 → Orth (D v)
  add : ∀ u l i j, D (u+l) i j = D u i j + D l i j

theorem Frame.cap {D : Vec → Array I} (h : Frame D) (hf : Defect f) :
    ∃ U L, Cap (D (sums f)) U L := by
  have hS := h.orth _ hf.norm
  rcases hf.split with hs | ⟨u,l,hu,hl,he⟩
  · exact ⟨_,_,cap_sign (h.sign _ hs) hS⟩
  · refine ⟨_,_,cap_split (h.sign _ hu) (h.sign _ hl) hS
      (h.orth _ hu.norm) (h.orth _ hl.norm) ?_⟩
    rw [he]
    exact h.add u l

end Border
end TwoPair
