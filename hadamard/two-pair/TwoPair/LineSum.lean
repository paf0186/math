module

public import TwoPair.Lines

/-!
# The direction matrix and the flatness test

The conference matrix has entry χ(j−i) for finite directions. The
infinite row and column consist of ones except for the zero diagonal.
-/

@[expose] public section

namespace TwoPair.Directions

open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def mix (w : Line F → ℤ) (i : Line F) := ∑ j, quadraticChar F (coeff i j) * w j

private theorem along_sum (hF : ringChar F ≠ 2) (d w : ℤ) :
    ∑ x : F, along d w x = ((Fintype.card F : ℤ)-1) * d := by
  have e (x : F) : along d w x = d + w*quadraticChar F x - (if x=0 then d else 0) := by
    by_cases hx : x=0 <;> simp [hx,along]
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,quadraticChar_sum_zero hF,
    sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem along_fibre (hF : ringChar F ≠ 2) (c z : F) (d w : ℤ) :
    (∑ x, if c*x=z then along d w x else 0) =
      d * (1-spike z) + quadraticChar F c * w * quadraticChar F z +
        (if c=0 then d*wave z else 0) := by
  by_cases hc : c=0
  · subst c
    by_cases hz : z=0
    · subst z
      simp only [zero_mul,ite_true,along_sum hF,quadraticChar_zero,wave_zero,spike]
      ring
    simp [hz,Ne.symm hz,wave_off hz,spike]
  obtain ⟨a,rfl⟩ := (Equiv.mulLeft₀ c hc).surjective z
  change (∑ x, if c*x=c*a then along d w x else 0) = _
  simp only [Equiv.mulLeft₀_apply,mul_right_inj' hc,sum_ite_eq',mem_univ,ite_true,
    ite_eq_right hc,add_zero]
  by_cases ha : a=0
  · simp [ha,along,spike]
  rw [along,ite_eq_right ha,spike,ite_eq_right (mul_ne_zero hc ha),map_mul]
  have he := quadraticChar_sq_one hc
  calc
    _ = d * (1-0) + w * (quadraticChar F c)^2 * quadraticChar F a := by rw [he]; ring
    _ = _ := by ring

theorem line_sum (hF : ringChar F ≠ 2) (d w : Line F → ℤ) (hd : ∑ i, d i = 1)
    (i : Line F) (z : F) : project (linear i) (plane d w) z =
      1 + d i * wave z + mix w i * quadraticChar F z := by
  rw [project_plane]
  simp only [along_fibre hF,coeff_zero,sum_add_distrib,← sum_mul,hd,sum_ite_eq,
    mem_univ,ite_true,mix]
  ring

theorem perfect_plane (hF : ringChar F ≠ 2) (d w : Line F → ℤ) (hd : ∑ i, d i = 1)
    (hp : ∀ i, (IsSign (d i) ∧ mix w i = 0) ∨
        (d i = 0 ∧ (mix w i)^2 = Fintype.card F))
    (x : F × F) : corr (plane d w) (plane d w) x = Sparse.energy x := by
  apply perfect linear unique_direction
  · rw [show Fintype.card (Line F) = Fintype.card F + 1 from Fintype.card_option]
    have := Fintype.card_pos (α:=F)
    omega
  intro i z
  have eq : project (linear i) (plane d w) =
      fun u => 1+d i*wave u+mix w i*quadraticChar F u := funext (line_sum hF d w hd i)
  rw [eq,Fintype.card_prod,Nat.cast_mul]
  rcases hp i with ⟨h,k⟩ | ⟨h,k⟩
  · simp only [k,zero_mul,add_zero,perfect_wave h]
    simp [spike,pow_two]
  · simp only [h,zero_mul,add_zero,perfect_char hF k]
    simp [spike,pow_two]

end TwoPair.Directions
