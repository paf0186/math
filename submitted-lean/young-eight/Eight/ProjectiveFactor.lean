import Eight.Squares
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/- Young 2612.10047, Lemma 4.1, odd prime powers. -/
noncomputable section
namespace Young.Eight.ProjectiveFactor
open Second Matrix Finset Projectivization OddPart

abbrev Vec (F : Type) := Fin 3 -> F
abbrev Plane (F : Type) [Field F] := Projectivization F (Vec F)

variable {F : Type} [Field F]

private theorem dual (i : Plane F) : Exists fun w => dotProduct i.rep w = 1 := by
  cases Function.ne_iff.mp i.rep_ne_zero with | intro k hk =>
  change i.rep k <> 0 at hk
  refine Exists.intro (Pi.single k (Inv.inv (i.rep k))) ?_
  rw [dotProduct_single, GroupWithZero.mul_inv_cancel _ hk]

private theorem separate (i j : Plane F) (ne : i <> j) :
    Exists fun w => dotProduct i.rep w = 0 /\ dotProduct j.rep w = 1 := by
  cases dual i with | intro u hu =>
  have ex : Exists fun v => dotProduct i.rep v = 0 /\ dotProduct j.rep v <> 0 := by
    by_contra! h
    apply ne
    rw [<- mk_rep i, <- mk_rep j, eq_comm, mk_eq_mk_iff']
    refine Exists.intro (dotProduct j.rep u) (dotProduct_eq _ _ ?_)
    intro v
    have z := h (v - dotProduct i.rep v .* u)
      (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hu, mul_one, sub_self])
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at z
    rw [smul_dotProduct, smul_eq_mul, z, mul_comm]
  cases ex with | intro v hv =>
  refine Exists.intro (Inv.inv (dotProduct j.rep v) .* v) ?_
  rw [dotProduct_smul, dotProduct_smul, hv.1, smul_zero, smul_eq_mul, mul_comm,
    GroupWithZero.mul_inv_cancel _ hv.2]
  exact And.intro rfl rfl

variable [Fintype F] [DecidableEq F]

private def chi (x : F) : Real := quadraticChar F x

private theorem chi_sq {x : F} (hx : x <> 0) : chi x * chi x = 1 := by
  unfold chi
  rw [<- pow_two]
  exact_mod_cast quadraticChar_sq_one hx

private def prodChi (i j : Plane F) (v : Vec F) : Real :=
  chi (dotProduct i.rep v) * chi (dotProduct j.rep v)

/- Average over translations in a direction dual to one of the rows. -/
omit [DecidableEq F] in
private theorem average (f : Vec F -> Real) (w : Vec F) (c : Real)
    (h : forall v, univ.sum (fun t : F => f (v + t .* w)) = c) :
    univ.sum f = (Fintype.card F : Real)^2*c := by
  apply (mul_right_inj' (by positivity : (Fintype.card F : Real) <> 0)).mp
  have shift (t : F) : univ.sum (fun v => f (v + t .* w)) = univ.sum f :=
    Equiv.sum_comp (Equiv.addRight (t .* w)) f
  have e := sum_comm (s := univ) (t := univ) (f := fun (v : Vec F) (t : F) => f (v + t .* w))
  simp only [h, shift, sum_const, card_univ, nsmul_eq_mul] at e
  rw [<- e]
  simp [Vec]
  ring

private theorem diag (i : Plane F) :
    univ.sum (prodChi i i) = (Fintype.card F : Real)^2*(Fintype.card F - (1 : Real)) := by
  cases dual i with | intro w hw =>
  apply average _ w
  intro v
  have sq (x : F) : chi x * chi x = 1 - if x = 0 then 1 else 0 := by
    split
    . next h => simp [chi, h]
    . next h => rw [chi_sq h, sub_zero]
  simp only [prodChi, dotProduct_add, dotProduct_smul, hw, smul_eq_mul, mul_one, sq]
  refine (Equiv.sum_comp (Equiv.addLeft (dotProduct i.rep v))
    (fun x => (1 : Real) - if x = 0 then 1 else 0)).trans ?_
  simp [sum_sub_distrib]

private theorem off (h : ringChar F <> 2) (i j : Plane F) (ne : i <> j) :
    univ.sum (prodChi i j) = 0 := by
  cases separate i j ne with | intro w hw =>
  have hz : univ.sum (chi (F := F)) = 0 := by
    unfold chi
    exact_mod_cast quadraticChar_sum_zero h
  rw [average _ w 0, mul_zero]
  intro v
  simp only [prodChi, dotProduct_add, dotProduct_smul, hw.1, hw.2, mul_zero, add_zero,
    smul_eq_mul, mul_one, <- mul_sum]
  have eq : univ.sum (fun t => chi (dotProduct j.rep v + t)) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft (dotProduct j.rep v)) chi).trans hz
  rw [eq, mul_zero]

variable [Fintype (Plane F)]

/- Scaling a nonzero vector multiplies both characters by the same sign. -/
private theorem descend (i j : Plane F) :
    univ.sum (prodChi i j) =
    ((Fintype.card F : Real)-1) * univ.sum (fun k : Plane F => prodChi i j k.rep) := by
  let e := nonZeroEquivProjectivizationProdUnits F (Vec F)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0, show prodChi i j 0 = 0 by simp [prodChi, chi],
    zero_add]
  have eq := Fintype.sum_equiv e (fun v => prodChi i j v.val)
    (fun z => prodChi i j z.1.rep) (by
      intro v
      change prodChi i j v.val = prodChi i j (mk F v.val v.property).rep
      cases exists_smul_eq_mk_rep F v.val v.property with | intro a ha =>
      rw [<- ha]
      change _ = prodChi i j ((a : F) .* v.val)
      have sq := chi_sq a.ne_zero
      unfold prodChi
      unfold chi at sq
      unfold chi
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        Int.cast_mul, Int.cast_mul, mul_mul_mul_comm, sq, one_mul])
  rw [eq, Fintype.sum_prod_type]
  have pos := show 0 < Fintype.card F from Fintype.card_pos
  simp [Fintype.card_units, Nat.cast_sub pos, mul_sum]

def matrix (F : Type) [Field F] [Fintype F] [DecidableEq F] : Mat (Plane F) :=
  Matrix.of fun i j => chi (dotProduct i.rep j.rep)

theorem factor [DecidableEq (Plane F)] (h : ringChar F <> 2) :
    Factor (matrix F) ((Fintype.card F : Real)^2) := by
  have symm (i j : Plane F) : matrix F j i = matrix F i j := by
    simp only [matrix, of_apply, dotProduct_comm j.rep i.rep]
  refine Factor.mk ?_ (Matrix.ext symm) ?_
  . intro i j
    change Entry (chi (dotProduct i.rep j.rep))
    by_cases e : dotProduct i.rep j.rep = 0
    . exact Or.inl (by simp [chi, e])
    right
    constructor <;> simpa using chi_sq e
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp_rw [show forall k, matrix F k j = matrix F j k from fun k => symm j k]
  change univ.sum (fun k : Plane F => prodChi i j k.rep) = _
  have size : (1 : Real) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  apply (mul_right_inj' (sub_ne_zero.mpr size.ne')).mp
  rw [<- descend]
  split
  . next e => subst j; rw [diag]; ring
  . next ne => simp [off h i j ne]

theorem order (F : Type) [Field F] [Fintype F] [Fintype (Plane F)] :
    Fintype.card (Plane F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [<- Nat.card_eq_fintype_card, card_of_finrank F (Vec F) (n := 3) (by simp [Vec])]
  simp [sum_range_succ, Nat.card_eq_fintype_card]
  ring

end Young.Eight.ProjectiveFactor
