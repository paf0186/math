module

public import TwoPair.Sums
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Three kinds of perfect line sums

Write r for the field size and χ for its quadratic character. When r=p²
in odd characteristic the projections rδ, 2−rδ and 1±pχ all have the
same autocorrelation r²δ.
-/

@[expose] public section

namespace TwoPair.Directions

open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def spike {X : Type} [Zero X] [DecidableEq X] (x : X) : ℤ := if x = 0 then 1 else 0

def wave (x : F) : ℤ := Fintype.card F * spike x - 1

theorem wave_zero : wave (0 : F) = (Fintype.card F : ℤ) - 1 := by simp [wave,spike]

theorem wave_off {x : F} (hx : x ≠ 0) : wave x = -1 := by simp [wave,spike,hx]

theorem sum_wave : ∑ x : F, wave x = 0 := by
  simp [wave,spike,mul_ite,sum_sub_distrib]

theorem corr_wave (d : F) :
    corr wave wave d = (Fintype.card F : ℤ) * wave d := by
  have hz : ∑ x, wave (x+d) = 0 := (Equiv.sum_comp (Equiv.addRight d) wave).trans sum_wave
  unfold corr
  simp only [show ∀ x, wave x * wave (x+d) =
      (if x=0 then (Fintype.card F : ℤ)*wave (x+d) else 0) - wave (x+d) by
        intro x; unfold wave; simp only [spike,sub_mul,mul_ite,mul_one,mul_zero,one_mul,ite_mul,zero_mul],
      sum_sub_distrib,hz,sub_zero]
  simp

theorem char_scale {z : F} (hz : z ≠ 0) (x : F) :
    corr (quadraticChar F) (quadraticChar F) (z*x) = corr (quadraticChar F) (quadraticChar F) x := by
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ ?_
  intro y
  change _ = quadraticChar F (z*y) * quadraticChar F (z*y+z*x)
  rw [← mul_add,map_mul,map_mul,mul_mul_mul_comm,← pow_two,quadraticChar_sq_one hz,one_mul]

theorem corr_char (hF : ringChar F ≠ 2) (d : F) :
    corr (quadraticChar F) (quadraticChar F) d = wave d := by
  let C := corr (quadraticChar F) (quadraticChar F)
  have h₀ : C 0 = (Fintype.card F : ℤ)-1 := by
    have e (x : F) : quadraticChar F x * quadraticChar F x = 1-spike x := by
      by_cases hx : x = 0
      · simp [hx,spike]
      rw [← pow_two,quadraticChar_sq_one hx]
      simp [spike,hx]
    simp only [C,corr,add_zero,e,sum_sub_distrib]
    simp [spike]
  have eq (x : F) : C x = wave x + (if x = 0 then 0 else C 1+1) := by
    by_cases hx : x = 0
    · rw [hx,h₀,wave_zero,ite_eq_left rfl,add_zero]
    have he : C x = C 1 := by simpa only [mul_one] using char_scale hx 1
    rw [he,wave_off hx,ite_eq_right hx]
    omega
  have he : ∑ x, C x = 0 := by
    rw [show C = _ from rfl, sum_corr, quadraticChar_sum_zero hF, zero_mul]
  have ht (x : F) : (if x = 0 then 0 else C 1+1) =
      (C 1+1)-(if x = 0 then C 1+1 else 0) := by split <;> simp
  conv_lhs at he => arg 2; ext x; rw [eq x,ht]
  rw [sum_add_distrib,sum_wave,zero_add,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',ite_eq_left (mem_univ _), ← sub_one_mul] at he
  have hc : (Fintype.card F : ℤ)-1 ≠ 0 := by
    have hh := Fintype.one_lt_card (α:=F)
    omega
  have hu := (mul_eq_zero.mp he).resolve_left hc
  change C d = _
  rw [eq,hu,ite_self,add_zero]

omit [DecidableEq F] in
private theorem plus_one (a : F → ℤ) (ha : ∑ x, a x = 0) (c : ℤ) (d : F) :
    corr (fun x => 1 + c * a x) (fun x => 1 + c * a x) d =
      (Fintype.card F : ℤ) + c^2 * corr a a d := by
  have hb : ∑ x, a (x+d) = 0 := (Equiv.sum_comp (Equiv.addRight d) a).trans ha
  have e (x y : ℤ) : (1+c*x)*(1+c*y) = 1+c*x+c*y+c^2*(x*y) := by ring
  simp only [corr,e,sum_add_distrib,← mul_sum,ha,hb,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem perfect_wave {a : ℤ} (ha : IsSign a) (d : F) :
    corr (fun x => 1+a*wave x) (fun x => 1+a*wave x) d =
      (Fintype.card F : ℤ)^2 * spike d := by
  rw [plus_one wave sum_wave, corr_wave, pow_two a, ha.sq, wave]
  ring

theorem perfect_char (hF : ringChar F ≠ 2) {a : ℤ} (ha : a^2 = Fintype.card F) (d : F) :
    corr (fun x => 1+a*quadraticChar F x) (fun x => 1+a*quadraticChar F x) d =
      (Fintype.card F : ℤ)^2 * spike d := by
  rw [plus_one _ (quadraticChar_sum_zero hF), corr_char hF, ha, wave]
  ring

end TwoPair.Directions
