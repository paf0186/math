module

public import TwoPair.Sums

/-!
# Bordering a sign array with constant row sums in each block

The row defect has one all-ones block for each outer row. The border
repairs these blocks. In even inner length the collapsed array of block
sums splits as a sum of two orthogonal sign arrays. In odd inner length
it can itself supply the sign array.
-/

@[expose] public section

namespace TwoPair.Border

open Finset

abbrev Array (I : Type) := I → I → ℤ
abbrev Blocks (I G : Type) := I → I → G → G → ℤ

def extend {I G : Type} (M : Blocks I G) (U L : Array I) :
    Matrix (I × Option G) (I × Option G) ℤ :=
  Matrix.of fun ix jy =>
    match ix.2, jy.2 with
    | none, none => L ix.1 jy.1
    | some x, some y => M ix.1 jy.1 x y
    | _, _ => U ix.1 jy.1

variable {I G : Type}

def Signed (U : Array I) := ∀ i j, IsSign (U i j)

variable [Fintype I] [DecidableEq I]

def dot (S U : Array I) (i k : I) := ∑ j, S i j * U k j

def Orth (U : Array I) :=
  ∀ i k, dot U U i k = if i=k then (Fintype.card I : ℤ) else 0

structure Cap (S U L : Array I) : Prop where
  side : Signed U
  corner : Signed L
  uorth : Orth U
  lorth : Orth L
  cross : ∀ i k, dot S U i k + dot U L i k = 0

variable {S U L : Array I}

/-- Polarization of three row identities suffices in the split case. -/
theorem cap_split (hu : Signed U) (hl : Signed L) (hs : Orth S)
    (hou : Orth U) (hol : Orth L) (he : ∀ i j, S i j = U i j + L i j) : Cap S U L := by
  refine ⟨hu,hl,hou,hol,fun i k => ?_⟩
  have e : dot S U i k + dot U L i k = dot S S i k - dot L L i k := by
    simp only [dot, ← sum_add_distrib, ← sum_sub_distrib]
    exact Fintype.sum_congr _ _ fun j => by rw [he,he]; ring
  rw [e,hs,hol,sub_self]

theorem cap_sign (hs : Signed S) (ho : Orth S) : Cap S S (-S) := by
  refine ⟨hs,fun i j => IsSign.neg (hs i j),ho,fun i k => ?_,fun i k => ?_⟩
  · simpa [dot] using ho i k
  · simp [dot,sum_neg_distrib]

variable [Fintype G] [DecidableEq G]

structure Core (M : Blocks I G) (S : Array I) : Prop where
  sign : ∀ i j x y, IsSign (M i j x y)
  collapse : ∀ i j x, ∑ y, M i j x y = S i j
  gram : ∀ i k x z, ∑ j, ∑ y, M i j x y * M k j z y =
    if i=k then (if x=z then (Fintype.card I : ℤ)*(Fintype.card G+1) else 0) -
      Fintype.card I else 0

variable {M : Blocks I G}

theorem core_border (hc : Core M S) (hb : Cap S U L) (i k : I) (x : G) :
    ∑ jy, extend M U L (i,some x) jy * extend M U L (k,none) jy = 0 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_option,extend,Matrix.of_apply,
    ← sum_mul,hc.collapse,sum_add_distrib]
  exact (add_comm _ _).trans (hb.cross i k)

theorem extend_inner (hc : Core M S) (hb : Cap S U L) (i k : I) (x z : Option G) :
    ∑ jy, extend M U L (i,x) jy * extend M U L (k,z) jy =
      if i=k ∧ x=z then (Fintype.card I : ℤ)*(Fintype.card G+1) else 0 := by
  cases x with
  | none =>
    cases z with
    | none =>
      simp only [Fintype.sum_prod_type,Fintype.sum_option,extend,Matrix.of_apply,
        sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      rw [show (∑ j, L i j * L k j) = _ from hb.lorth i k,
        show (∑ j, U i j * U k j) = _ from hb.uorth i k]
      by_cases e : i = k <;> simp [e]
      ring
    | some z =>
      simp only [reduceCtorEq,and_false,ite_false]
      simpa only [mul_comm] using core_border hc hb k i z
  | some x =>
    cases z with
    | none =>
      simp only [reduceCtorEq,and_false,ite_false]
      exact core_border hc hb i k x
    | some z =>
      simp only [Fintype.sum_prod_type,Fintype.sum_option,extend,Matrix.of_apply,
        sum_add_distrib,hc.gram,Option.some.injEq]
      rw [show (∑ j, U i j * U k j) = _ from hb.uorth i k]
      by_cases e : i=k <;> simp [e]

variable [Nonempty I] [Nonempty G]

theorem extend_hadamard (hc : Core M S) (hb : Cap S U L) : (extend M U L).IsHadamard := by
  refine Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
  · rintro ⟨i,_|x⟩ ⟨j,_|y⟩ <;> apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    · exact hb.corner i j
    · exact hb.side i j
    · exact hb.side i j
    · exact hc.sign i j x y
  · ext ⟨i,x⟩ ⟨k,z⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Fintype.card_prod,Fintype.card_option,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,Prod.mk.injEq,mul_ite,mul_one,mul_zero]
    exact extend_inner hc hb i k x z
  · rw [isRegular_iff_ne_zero]
    exact_mod_cast Fintype.card_ne_zero

theorem extend_order (hc : Core M S) (hb : Cap S U L) :
    HasHadamard (Fintype.card I * (Fintype.card G+1)) := by
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (I × Option G) = Fintype.card I * (Fintype.card G+1) by simp)
  exact ⟨_, (extend_hadamard hc hb).reindex e e⟩

end TwoPair.Border
