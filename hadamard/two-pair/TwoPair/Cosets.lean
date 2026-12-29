module

public import TwoPair.PlaneFactor
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic character sums on a subfield and its affine cosets

Every nonzero element of the small field is a square in the quadratic
extension. Scaling by those elements permutes the noncentral parallel
lines transitively. This suffices to evaluate their character sums.
-/

@[expose] public section

namespace TwoPair.Directions

open Finset

variable {K F : Type} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]

structure Quadratic (e : K →+* F) : Prop where
  size : Fintype.card F = Fintype.card K ^ 2
  odd : Odd (Fintype.card K)
  char : ringChar F ≠ 2

variable {e : K →+* F} {c d : F}

theorem Quadratic.square (h : Quadratic e) {x : K} (hx : x ≠ 0) :
    quadraticChar F (e x) = 1 := by
  have hn : e x ≠ 0 := fun g => hx (e.injective (g.trans e.map_zero.symm))
  rw [quadraticChar_eq_pow_of_char_ne_two h.char hn,ite_eq_left_iff]
  intro hm
  exfalso
  apply hm
  obtain ⟨t,ht⟩ := h.odd
  have hp : Fintype.card F / 2 = (Fintype.card K-1)*(t+1) := by
    rw [h.size,ht, Nat.add_sub_cancel]
    rw [show (2*t+1)^2 = 2 * (2*t*(t+1)) + 1 by ring]
    omega
  rw [hp,pow_mul,← map_pow,FiniteField.pow_card_sub_one_eq_one x hx,map_one,one_pow]

theorem Quadratic.neg_one (h : Quadratic e) : quadraticChar F (-1) = 1 := by
  simpa only [map_neg,map_one] using h.square (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0))

def coords (e : K →+* F) (c d : F) (a : K × K) : F := c*e a.1 + d*e a.2

theorem Quadratic.axes (h : Quadratic e) (hc : IsSign (quadraticChar F c))
    (hd : quadraticChar F d = -quadraticChar F c) :
    Function.Bijective (coords e c d) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_prod,h.size,pow_two]⟩
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  change c*e x+d*e y = c*e u+d*e v at he
  have eq : c*e (x-u) = d*e (v-y) := by
    rw [map_sub,map_sub,mul_sub,mul_sub,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm,add_left_comm,add_assoc] using he
  have k : d ≠ 0 := by
    rw [ne_eq, ← quadraticChar_eq_zero_iff (F:=F),hd]
    exact neg_ne_zero.mpr hc.ne
  have hx : x=u := by
    by_contra hh
    have hh' := h.square (sub_ne_zero.mpr hh)
    have eg := congrArg (quadraticChar F) eq
    rw [map_mul,map_mul,hh',hd,mul_one] at eg
    by_cases hy : v=y
    · rw [hy,sub_self,map_zero,quadraticChar_zero,mul_zero] at eg
      exact hc.ne eg
    rw [h.square (sub_ne_zero.mpr hy),mul_one] at eg
    exact hc.ne (by omega)
  rw [hx,sub_self,map_zero,mul_zero] at eq
  have hy := (mul_eq_zero.mp eq.symm).resolve_left k
  exact Prod.ext hx (sub_eq_zero.mp (e.injective (hy.trans e.map_zero.symm))).symm

def rowSum (e : K →+* F) (c d : F) (y : K) :=
  ∑ x : K, quadraticChar F (coords e c d (x,y))

theorem Quadratic.central (h : Quadratic e) (c d : F) :
    rowSum e c d 0 = ((Fintype.card K : ℤ)-1) * quadraticChar F c := by
  classical
  have eq (x : K) : quadraticChar F (coords e c d (x,0)) =
      quadraticChar F c - if x=0 then quadraticChar F c else 0 := by
    simp only [coords, map_zero, mul_zero, add_zero, map_mul]
    by_cases hx : x=0
    · rw [hx,map_zero,quadraticChar_zero,mul_zero,ite_eq_left rfl,sub_self]
    rw [h.square hx,ite_eq_right hx,sub_zero,mul_one]
  simp only [rowSum,eq,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,sub_one_mul]

theorem Quadratic.parallel (h : Quadratic e) (c d : F) {y : K} (hy : y ≠ 0) :
    rowSum e c d y = rowSum e c d 1 := by
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ y hy) _ _ ?_
  intro x
  have eq : coords e c d (y*x,y) = e y * coords e c d (x,1) := by
    simp only [coords,map_mul,map_one]
    ring
  rw [Equiv.mulLeft₀_apply,eq,map_mul,h.square hy,one_mul]

theorem Quadratic.other (h : Quadratic e) (hc : IsSign (quadraticChar F c))
    (hd : quadraticChar F d = -quadraticChar F c) :
    rowSum e c d 1 = -quadraticChar F c := by
  classical
  have total : ∑ y, rowSum e c d y = 0 := by
    unfold rowSum
    rw [sum_comm,← Fintype.sum_prod_type' (f:=fun x y => quadraticChar F (coords e c d (x,y)))]
    exact (Equiv.sum_comp (Equiv.ofBijective _ (h.axes hc hd)) (quadraticChar F)).trans
      (quadraticChar_sum_zero h.char)
  have eq (y : K) : rowSum e c d y = rowSum e c d 1 +
      if y=0 then rowSum e c d 0 - rowSum e c d 1 else 0 := by
    by_cases hy : y=0
    · rw [hy,ite_eq_left rfl]; ring
    rw [ite_eq_right hy,add_zero,h.parallel c d hy]
  conv_lhs at total => arg 2; ext y; rw [eq y]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_univ _),
    h.central c d] at total
  have hn : (Fintype.card K : ℤ)-1 ≠ 0 := by
    have := Fintype.one_lt_card (α:=K)
    omega
  apply mul_left_cancel₀ hn
  linear_combination total

theorem Quadratic.row (h : Quadratic e) [DecidableEq K] (hc : IsSign (quadraticChar F c))
    (hd : quadraticChar F d = -quadraticChar F c) (x y t : K) :
    (∑ z, quadraticChar F (coords e c d (z,y) - coords e c d (x,t))) =
      (if y=t then (Fintype.card K : ℤ)*quadraticChar F c else 0) - quadraticChar F c := by
  have eq : (∑ z, quadraticChar F (coords e c d (z,y) - coords e c d (x,t))) =
      rowSum e c d (y-t) := by
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ ?_
    intro z
    congr 1
    simp only [coords,Equiv.subRight_apply,map_sub]
    ring
  rw [eq]
  by_cases hy : y=t
  · rw [ite_eq_left hy,hy,sub_self,h.central,sub_one_mul]
  rw [ite_eq_right hy,h.parallel _ _ (sub_ne_zero.mpr hy),h.other hc hd,zero_sub]

end TwoPair.Directions
