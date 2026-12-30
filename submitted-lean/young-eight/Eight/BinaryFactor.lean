import Eight.Squares
import Mathlib.FieldTheory.Finite.Trace

/- Young 2612.10047, Lemma 4.1, powers of two. -/
noncomputable section
namespace Young.Eight.BinaryFactor
open Second Matrix Finset OddPart

variable {F : Type} [Field F] [Fintype F] {n : Nat}

theorem cube_bijective (size : Fintype.card F = 2^(2*n+1)) :
    Function.Bijective (fun x : F => x^3) := by
  have cop : (Nat.card (Units F)).Coprime 3 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, size, Nat.coprime_comm,
      Nat.prime_three.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    have m := Nat.pow_sub_one_mod_pow_sub_one 2 2 (2*n+1)
    rw [show (2*n+1) % 2 = 1 by omega] at m
    exact fun h => absurd (m.symm.trans h) (by decide)
  have inj : Function.Injective (fun x : F => x^3) := by
    intro x y e
    change x^3 = y^3 at e
    by_cases a : x = 0
    . symm; simpa [a] using e.symm
    by_cases b : y = 0
    . simpa [b] using e
    have eq : (Units.mk0 x a)^3 = (Units.mk0 y b)^3 := Units.ext (by simpa using e)
    exact congrArg Units.val ((powCoprime cop).injective eq)
  exact And.intro inj (Finite.surjective_of_injective inj)

private def sign (x : ZMod 2) : Real := if x = 0 then 1 else -1

private theorem sign_add (x y : ZMod 2) : sign (x+y) = sign x * sign y := by
  have cases2 : forall z : ZMod 2, z = 0 \/ z = 1 := by decide
  rcases cases2 x with rfl | rfl <;> rcases cases2 y with rfl | rfl <;>
    simp [sign, CharTwo.add_self_eq_zero]

variable [Algebra (ZMod 2) F]

private def psi (x : F) := sign (Algebra.trace (ZMod 2) F x)

omit [Fintype F] in
private theorem psi_add (x y : F) : psi (x+y) = psi x * psi y := by
  rw [psi, map_add, sign_add]
  rfl

omit [Fintype F] in
private theorem psi_zero : psi (0 : F) = 1 := by simp [psi, sign]

private theorem psi_sq (x : F) : psi (x^2) = psi x := by
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at h
  exact congrArg sign h

private theorem total : univ.sum (psi (F := F)) = 0 := by
  cases Algebra.trace_surjective (ZMod 2) F 1 with | intro t ht =>
  have m : psi t = -1 := by simp [psi, ht, sign]
  have e : univ.sum (fun x => psi (t+x)) = univ.sum psi := Equiv.sum_comp (Equiv.addLeft t) psi
  simp only [psi_add, m, neg_one_mul, sum_neg_distrib] at e
  linarith

variable [DecidableEq F]

private theorem orth (c : F) :
    univ.sum (fun x => psi (c*x)) = if c = 0 then (Fintype.card F : Real) else 0 := by
  split
  . next h => simp [h, psi_zero]
  . next h => exact (Equiv.sum_comp (Units.mk0 c h).mulLeft psi).trans total

private def raw (x : F) : Real := univ.sum fun y => psi (y^3 + x*y)

omit [DecidableEq F] in
private theorem raw_zero (cub : Function.Bijective (fun x : F => x^3)) :
    raw (0 : F) = 0 := by
  simpa [raw] using (cub.sum_comp psi).trans total

variable [CharP F 2]

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] in
private theorem radical (cub : Function.Bijective (fun x : F => x^3)) (h : F) :
    h + h^4 = 0 <-> h = 0 \/ h = 1 := by
  rw [show h + h^4 = h*(1+h^3) by ring, mul_eq_zero, CharTwo.add_eq_zero]
  have iff : 1 = h^3 <-> 1 = h := by
    simpa using (cub.injective.eq_iff (a := 1) (b := h))
  rw [iff, eq_comm (a := (1 : F))]

/- Squaring h^2*y inside the trace combines the two mixed terms. -/
omit [DecidableEq F] in
private theorem shift (x y h : F) :
    psi (y^3+x*y) * psi ((y+h)^3+x*(y+h)) =
      psi (h^3+x*h) * psi ((h+h^4)*y^2) := by
  have e : (y+h)^3+x*(y+h) = (y^3+x*y) + ((h^3+x*h) + (h*y^2+h^2*y)) := by
    rw [pow_succ (y+h) 2, CharTwo.add_sq]
    ring
  rw [<- psi_add, e, CharTwo.add_cancel_left, psi_add, psi_add (h*y^2),
    <- psi_sq (h^2*y), <- psi_add, show h*y^2+(h^2*y)^2 = (h+h^4)*y^2 by ring]

private theorem shift_sum (cub : Function.Bijective (fun x : F => x^3)) (x h : F) :
    univ.sum (fun y => psi (y^3+x*y) * psi ((y+h)^3+x*(y+h))) =
      (if h = 0 then (Fintype.card F : Real) else 0) +
      (if h = 1 then psi (1+x)*Fintype.card F else 0) := by
  have sq : Function.Bijective (fun y : F => y^2) := by
    have inj : Function.Injective (fun y : F => y^2) := by
      simpa only [pow_two] using (CharTwo.mul_self_injective (R := F))
    exact And.intro inj (Finite.surjective_of_injective inj)
  simp_rw [shift, <- mul_sum]
  rw [sq.sum_comp (fun y => psi ((h+h^4)*y)), orth]
  simp only [radical cub]
  by_cases h0 : h = 0
  . simp [h0, psi_zero]
  by_cases h1 : h = 1
  . simp [h1]
  simp [h0, h1]

private theorem raw_square (cub : Function.Bijective (fun x : F => x^3)) (x : F) :
    raw x ^ 2 = Fintype.card F + psi (1+x)*Fintype.card F := by
  rw [raw, pow_two, Fintype.sum_mul_sum]
  have e (y : F) :
      univ.sum (fun z => psi (y^3+x*y)*psi (z^3+x*z)) =
      univ.sum (fun h => psi (y^3+x*y)*psi ((y+h)^3+x*(y+h))) :=
    (Equiv.sum_comp (Equiv.addLeft y) (fun z => psi (y^3+x*y)*psi (z^3+x*z))).symm
  simp_rw [e]
  rw [sum_comm]
  simp [shift_sum cub, sum_add_distrib]

/- A change of variable puts each dilate in the same additive character basis. -/
private def transform (a x : F) : Real := univ.sum fun y => psi (a*y^3+x*y)

omit [DecidableEq F] [CharP F 2] in
private theorem dilate (i : Units F) (x : F) :
    raw (i.val*x) = transform ((Inv.inv i).val^3) x := by
  unfold raw transform
  apply Fintype.sum_equiv i.mulLeft
  intro y
  change _ = psi ((Inv.inv i).val^3*(i.val*y)^3+x*(i.val*y))
  rw [<- mul_pow, <- mul_assoc, Units.inv_mul, one_mul]
  ring_nf

private theorem pair_sum (a b y z : F) :
    univ.sum (fun x => psi (a*y^3+x*y)*psi (b*z^3+x*z)) =
      if y = z then psi ((a+b)*y^3)*Fintype.card F else 0 := by
  have eq (x : F) : psi (a*y^3+x*y)*psi (b*z^3+x*z) =
      psi (a*y^3+b*z^3)*psi ((y+z)*x) := by
    rw [<- psi_add, <- psi_add]
    congr 1
    ring
  simp only [eq, <- mul_sum, orth, CharTwo.add_eq_zero]
  split
  . next h => rw [h, add_mul]
  . exact mul_zero _

private theorem transform_inner (cub : Function.Bijective (fun x : F => x^3)) (a b : F) :
    univ.sum (fun x => transform a x * transform b x) =
      if a = b then (Fintype.card F : Real)^2 else 0 := by
  simp only [transform, Fintype.sum_mul_sum]
  rw [sum_comm]
  have inner (y : F) :
      univ.sum (fun x => univ.sum (fun z => psi (a*y^3+x*y)*psi (b*z^3+x*z))) =
        psi ((a+b)*y^3)*Fintype.card F := by
    rw [sum_comm]
    simp [pair_sum]
  simp_rw [inner, <- sum_mul]
  rw [cub.sum_comp (fun y => psi ((a+b)*y)), orth]
  simp only [CharTwo.add_eq_zero, ite_mul, zero_mul, pow_two]

private theorem inner (cub : Function.Bijective (fun x : F => x^3)) (i j : Units F) :
    univ.sum (fun k : Units F => raw (i.val*k.val)*raw (j.val*k.val)) =
      if i = j then (Fintype.card F : Real)^2 else 0 := by
  have h : univ.sum (fun x : F => raw (i.val*x)*raw (j.val*x)) =
      if i = j then (Fintype.card F : Real)^2 else 0 := by
    simp only [dilate, transform_inner cub, cub.injective.eq_iff,
      Units.val_injective.eq_iff, _root_.inv_inj]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, mul_zero, mul_zero, raw_zero cub,
    zero_mul, zero_add] at h
  exact (Fintype.sum_equiv unitsEquivNeZero _ _ (fun _ => rfl)).trans h

def matrix (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] (n : Nat) : Mat (Units F) :=
  Matrix.of fun i j => raw (i.val*j.val) / 2^(n+1)

theorem factor (size : Fintype.card F = 2^(2*n+1)) :
    Factor (matrix F n) (((2^n)^2 : Nat) : Real) := by
  have cub := cube_bijective size
  have q : (Fintype.card F : Real) = 2^(2*n+1) := by exact_mod_cast size
  have norm : (2^(n+1) : Real)^2 = 2*Fintype.card F := by
    rw [q, <- pow_mul, show (n+1)*2 = 2*n+1+1 by omega, pow_succ']
  have symm (i j : Units F) : matrix F n j i = matrix F n i j := by
    simp only [matrix, of_apply, mul_comm j.val i.val]
  refine Factor.mk ?_ (Matrix.ext symm) ?_
  . intro i j
    let x := i.val*j.val
    change Entry (raw x / 2^(n+1))
    have sq := raw_square cub x
    have dich : psi (1+x) = 1 \/ psi (1+x) = -1 := by
      unfold psi sign
      split <;> simp
    rcases dich with e | e
    . have one : raw x / 2^(n+1) * (raw x / 2^(n+1)) = 1 := by
        rw [<- pow_two, div_pow, sq, e, one_mul, <- two_mul, <- norm, div_self (by positivity)]
      right
      constructor <;> simpa using one
    . rw [e, neg_one_mul, add_neg_cancel, sq_eq_zero_iff] at sq
      exact Or.inl (by rw [sq, zero_div])
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [show forall k, matrix F n k j = matrix F n j k from fun k => symm j k]
  simp only [matrix, of_apply, div_mul_div_comm, <- sum_div, <- pow_two, inner cub, norm]
  split
  . rw [mul_one, q, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [show 2^(2*n+1) = 2*(2^n : Real)^2 by rw [pow_succ', <- pow_mul, mul_comm 2 n]]
    field_simp
  . simp

end Young.Eight.BinaryFactor
