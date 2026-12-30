import Package.Targets
import Young.Dyadic

/-! Fourth roots and rotation cells, as in Kline, Zenodo 24597897 v0.1.0,
Section 2. -/

open Matrix Finset

noncomputable section
namespace Young.SignedOrders
open Eight.Rows.Signed Primes8p

set_option autoImplicit false

theorem fourthRoot_cases {z : Complex} (h : z^4 = 1) :
    z = 1 \/ z = -1 \/ z = Complex.I \/ z = -Complex.I := by
  have hh : (z^2)^2 = 1^2 := by rw [<- pow_mul]; simpa using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hz | hz
  . exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show z^2 = (1 : Complex)^2 by simpa using hz)).imp
      id Or.inl
  . rw [<- Complex.I_sq] at hz
    exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hz))

theorem fourthRoot_unit {z : Complex} (h : z^4 = 1) : Membership.mem (unitary Complex) z := by
  rcases fourthRoot_cases h with h|h|h|h <;> simp [h, Unitary.mem_iff, Complex.I_mul_I]

theorem realSign_fourthRoot {x : Real} (h : Membership.mem (unitary Real) x) :
    (x : Complex)^4 = 1 := by
  exact_mod_cast (show x^4 = 1 by rw [show (4 : Nat) = 2*2 by decide, pow_mul, sign_sq h, one_pow])

theorem quaternaryOfReal {n : Nat} (h : H n) : Quaternary n := by
  choose A ha using h
  let Z := A.map (algebraMap Real Complex)
  have hv (i j : Fin n) : Z i j ^ 4 = 1 := realSign_fourthRoot (ha.apply_mem i j)
  refine Exists.intro Z (And.intro ?_ hv)
  by_cases h0 : n = 0
  . subst n
    exact IsHadamard.mk (fun i => i.elim0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  apply IsHadamard.of_mul_conjTranspose (fun i j => fourthRoot_unit (hv i j)) _ _
  . ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) Real => M i j) ha.mul_conjTranspose
    simpa [Z, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, apply_ite] using
      congrArg Complex.ofReal h
  . rw [Fintype.card_fin]
    exact IsRegular.of_ne_zero (by exact_mod_cast h0)

theorem quaternaryMul {a b : Nat} (h : Quaternary a) (g : Quaternary b) :
    Quaternary (a*b) := by
  choose A ha using h
  choose B hb using g
  let e := finProdFinEquiv (m := a) (n := b)
  refine Exists.intro ((Matrix.kronecker A B).submatrix e.symm e.symm)
    (And.intro ((ha.1.kronecker hb.1).reindex e e) ?_)
  intro i j
  simp [mul_pow, ha.2, hb.2]

private def a (z : Complex) := z.re - z.im
private def b (z : Complex) := z.re + z.im

private def entry (z : Complex) (i j : Bool) : Real :=
  match i, j with
  | false, false => a z
  | false, true => b z
  | true, false => -b z
  | true, true => a z

private theorem entry_unit {z : Complex} (h : z^4 = 1) (i j : Bool) :
    Membership.mem (unitary Real) (entry z i j) := by
  rcases fourthRoot_cases h with h|h|h|h <;> cases i <;> cases j <;>
    norm_num [h, entry, a, b, Unitary.mem_iff]

private theorem entry_dot (z w : Complex) (i j : Bool) :
    entry z i true * entry w j true + entry z i false * entry w j false =
      if i = j then 2*(z*star w).re else if i then -2*(z*star w).im else 2*(z*star w).im := by
  cases i <;> cases j <;>
    simp [entry, a, b, Complex.mul_re, Complex.mul_im] <;> ring

theorem cellsOfQuaternary {n : Nat} (h : Quaternary n) : Cells n := by
  classical
  choose A ha using h
  let Z : Matrix (Prod (Fin n) Bool) (Prod (Fin n) Bool) Real :=
    of (fun i j => entry (A i.1 j.1) i.2 j.2)
  refine Exists.intro Z (And.intro ?_ (fun _ _ => And.intro rfl rfl))
  by_cases h0 : n = 0
  . subst n
    exact IsHadamard.mk (fun i => i.1.elim0) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  refine IsHadamard.of_mul_conjTranspose (A := Z) (fun i j => entry_unit (ha.2 i.1 j.1) i.2 j.2) ?_ ?_
  . ext x y
    cases x with | mk i u =>
    cases y with | mk j v =>
    have g : (univ.sum fun k => A i k * star (A j k)) = if i = j then (n : Complex) else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
        congrArg (fun M : Matrix (Fin n) (Fin n) Complex => M i j) ha.1.mul_conjTranspose
    have re : (univ.sum fun k => (A i k * star (A j k)).re) = if i = j then (n : Real) else 0 := by
      rw [<- Complex.re_sum, g]
      by_cases he : i = j <;> simp [he]
    have im : (univ.sum fun k => (A i k * star (A j k)).im) = 0 := by
      rw [<- Complex.im_sum, g]
      by_cases he : i = j <;> simp [he]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, conjTranspose_apply,
      star_trivial, Z, Matrix.of_apply, entry_dot, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    cases u <;> cases v <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, if_true, if_false,
        if_pos rfl, <- Finset.mul_sum, re, im, mul_zero, Nat.cast_mul, Nat.cast_ofNat] <;>
      split_ifs <;> ring
  . apply IsRegular.of_ne_zero
    have hc : Ne (Fintype.card (Prod (Fin n) Bool)) 0 := by simp [h0]
    exact_mod_cast hc

theorem tiledOfQuaternary {n : Nat} (h : Quaternary n) : Tiled n := by
  choose A ha using cellsOfQuaternary h
  refine Exists.intro A (And.intro ha.1 (fun i j => ?_))
  rw [(ha.2 i j).1, (ha.2 i j).2]
  have h1 := sign_sq (ha.1.apply_mem (i,false) (j,false))
  have h2 := sign_sq (ha.1.apply_mem (i,false) (j,true))
  calc
    _ = -(A (i,false) (j,false)^2 * A (i,false) (j,true)^2) := by ring
    _ = -1 := by rw [h1, h2, one_mul]

theorem realOfTiled {n : Nat} (h : Tiled n) : H (2*n) := by
  choose A ha using h
  let e : Equiv (Prod (Fin n) Bool) (Fin (2*n)) := Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])
  exact Exists.intro _ (ha.1.reindex e e)

theorem rowOfQuaternary {n : Nat} (h : Quaternary n) : Row n :=
  And.intro h (And.intro (tiledOfQuaternary h) (realOfTiled (tiledOfQuaternary h)))

end Young.SignedOrders
