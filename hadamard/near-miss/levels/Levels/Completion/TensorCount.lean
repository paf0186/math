module

public import Levels.Completion.Failure
public import Levels.Completion.Odd.Example
public import Levels.Completion.Parity
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! The maximum number of rows that can be adjoined after tensoring a
fixed matching transversal with a Hadamard matrix. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
open scoped BigOperators

namespace Pair

variable {q t m : Nat} (p : Pair q)

/-- The first column of the first half of a paired word. -/
def firstColumn : Both q :=
  Sum.inl (Fin.mk 0 (by have := p.order; omega))

/-- Perpendicular sign lines, represented by their sign word with first entry one. -/
def PerpSigns := {w : Word q // And (p.Addition w) (w p.firstColumn = 1)}

instance perpSignsFinite : Finite p.PerpSigns := by
  classical
  let code (w : p.PerpSigns) : Both q -> Bool := fun j => decide (w.val j = 1)
  apply Finite.of_injective code
  intro u v h
  apply Subtype.ext
  funext j
  have e : decide (u.val j = 1) = decide (v.val j = 1) := congrFun h j
  rcases u.property.1.1 j with hu | hu <;> rcases v.property.1.1 j with hv | hv <;>
    first | exact hu.trans hv.symm | simp [hu, hv] at e

private theorem normalized (p : Pair q) {w : Word q} (hw : p.Addition w) :
    Exists fun v : p.PerpSigns => forall j, w j = w p.firstColumn * v.val j := by
  rcases hw.1 p.firstColumn with h | h
  . exact Exists.intro (Subtype.mk w (And.intro hw h)) (fun j => by simp [h])
  . have hn : p.Addition (-w) := by
      refine And.intro (fun j => ?_) (fun i => by rw [dotProduct_neg, hw.2 i, neg_zero])
      rcases hw.1 j with hj | hj
      . exact Or.inr (by simp [hj])
      . exact Or.inl (by simp [hj])
    exact Exists.intro (Subtype.mk (-w) (And.intro hn (by simp [h]))) (fun j => by simp [h])

private theorem perpSigns_dot {u v : p.PerpSigns} (hne : Ne u v) :
    dotProduct u.val v.val = 0 := by
  apply p.orthogonal_additions u.property.1 v.property.1
  . exact fun h => hne (Subtype.ext h)
  . intro h
    have e := congrFun h p.firstColumn
    simp [u.property.2, v.property.2] at e

private theorem adds_card : p.Adds (Nat.card p.PerpSigns) := by
  classical
  let := Fintype.ofFinite p.PerpSigns
  have hc : Nat.card p.PerpSigns = Fintype.card p.PerpSigns := Nat.card_eq_fintype_card
  let e := (Fintype.equivFinOfCardEq hc.symm).symm
  exact Exists.intro (fun i => (e i).val) (And.intro (fun i => (e i).property.1)
    (fun _ _ h => p.perpSigns_dot (fun he => h (e.injective he))))

/-- A family of pairwise orthogonal sign rows perpendicular to the tensor
of a square factor and the kept rows of a pair. -/
def TensorAdds (Q : Mat t) (m : Nat) :=
  Exists fun f : Fin m -> Prod (Fin t) (Both q) -> Int =>
    And (forall i, Signs (f i))
      (And (forall i j, Ne i j -> dotProduct (f i) (f j) = 0)
        (forall i r, dotProduct ((Matrix.kronecker Q (Matrix.of p.keep)) r) (f i) = 0))

private theorem tensor_dot_left {I J : Type} [Fintype I] [Fintype J]
    (u : I -> Int) (v : J -> Int) (w : Prod I J -> Int) :
    dotProduct (fun x => u x.1 * v x.2) w =
      univ.sum (fun i => u i * dotProduct v (fun j => w (i, j))) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

private theorem tensor_dot_tensor {I J : Type} [Fintype I] [Fintype J]
    (u u' : I -> Int) (v v' : J -> Int) :
    dotProduct (fun x : Prod I J => u x.1 * v x.2) (fun x => u' x.1 * v' x.2) =
      dotProduct u u' * dotProduct v v' := by
  rw [tensor_dot_left]
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Multiplying the row equations by the transpose of Q recovers the
orthogonality equations in each slice. -/
private theorem slice_addition {Q : Mat t} (ht : 0 < t) (hQ : IsHadamard Q)
    {w : Prod (Fin t) (Both q) -> Int} (hw : Signs w)
    (hperp : forall r, dotProduct ((Matrix.kronecker Q (Matrix.of p.keep)) r) w = 0)
    (a : Fin t) : p.Addition (fun j => w (a, j)) := by
  refine And.intro (fun j => hw (a, j)) (fun i => ?_)
  let v (b : Fin t) := dotProduct (p.keep i) (fun j => w (b, j))
  have hzero : Q.mulVec v = 0 := by
    funext r
    exact (tensor_dot_left (Q r) (p.keep i) w).symm.trans (hperp (r, i))
  have hscaled : HSMul.hSMul (t : Int) v = 0 := calc
    _ = (Q.transpose * Q).mulVec v := by
      rw [hQ.transpose_mul, smul_mulVec, one_mulVec]
    _ = Q.transpose.mulVec (Q.mulVec v) := (mulVec_mulVec v Q.transpose Q).symm
    _ = 0 := by rw [hzero, mulVec_zero]
  have ha : (t : Int) * v a = 0 := congrFun hscaled a
  exact (mul_eq_zero.mp ha).resolve_left (by exact_mod_cast ht.ne')

private theorem tensorAdds_of_adds {Q : Mat t} (hQ : IsHadamard Q) (hf : p.Adds m) :
    p.TensorAdds Q (t * m) := by
  cases hf
  rename_i f hf
  let e : Equiv (Fin (t * m)) (Prod (Fin t) (Fin m)) := finProdFinEquiv.symm
  refine Exists.intro (fun i x => Q (e i).1 x.1 * f (e i).2 x.2)
    (And.intro ?_ (And.intro ?_ ?_))
  . intro i j
    rcases hQ.1 (e i).1 j.1 with h | h <;>
      rcases (hf.1 (e i).2).1 j.2 with hj | hj <;> simp [h, hj, Sign]
  . intro i j hij
    rw [tensor_dot_tensor]
    by_cases h : (e i).1 = (e j).1
    . have h' : Ne (e i).2 (e j).2 := fun he => hij (e.injective (Prod.ext h he))
      rw [hf.2 _ _ h', mul_zero]
    . rw [show dotProduct (Q (e i).1) (Q (e j).1) = 0 by
            simpa only [rowDot, dotProduct, ite_eq_right h] using
              hQ.rowDot_eq (e i).1 (e j).1,
          zero_mul]
  . intro i r
    cases r
    rename_i r s
    change dotProduct (fun x : Prod (Fin t) (Both q) => Q r x.1 * p.keep s x.2)
      (fun x => Q (e i).1 x.1 * f (e i).2 x.2) = 0
    rw [tensor_dot_tensor, (hf.1 (e i).2).2 s, mul_zero]

/-- An orthogonal family of nonzero sign words is independent over the rationals. -/
private theorem sign_rows_independent {J : Type} [Fintype J] [Nonempty J]
    (f : Fin m -> J -> Int) (hs : forall i, Signs (f i))
    (ho : forall i j, Ne i j -> dotProduct (f i) (f j) = 0) :
    LinearIndependent Rat (fun i j => (f i j : Rat)) := by
  classical
  let g (i : Fin m) (j : J) : Rat := f i j
  have gram (i j : Fin m) : dotProduct (g i) (g j) =
      if i = j then (Fintype.card J : Rat) else 0 := by
    have cast_dot : dotProduct (g i) (g j) = ((dotProduct (f i) (f j) : Int) : Rat) := by
      simp [g, dotProduct]
    rw [cast_dot]
    by_cases h : i = j
    . subst j
      simp [signs_dot (hs i)]
    . simp [ho i j h, h]
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  change s.sum (fun j => HSMul.hSMul (c j) (g j)) = 0 at h
  have he := congrArg (fun x => dotProduct x (g i)) h
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, gram, mul_ite, mul_zero,
    Finset.sum_ite_eq', hi, ite_true, zero_dotProduct] at he
  exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Fintype.card_ne_zero)

private theorem tensorAdds_le {Q : Mat t} (ht : 0 < t) (hQ : IsHadamard Q)
    (h : p.TensorAdds Q m) : m <= t * Nat.card p.PerpSigns := by
  classical
  let := Fintype.ofFinite p.PerpSigns
  let : Nonempty (Prod (Fin t) (Both q)) := Nonempty.intro (Fin.mk 0 ht, p.firstColumn)
  cases h
  rename_i f hf
  let g (i : Fin m) (x : Prod (Fin t) (Both q)) : Rat := f i x
  -- Each new row is in the span of the representatives supported on single slices.
  let padded (v : Prod (Fin t) p.PerpSigns) (x : Prod (Fin t) (Both q)) : Rat :=
    if x.1 = v.1 then (v.2.val x.2 : Rat) else 0
  have hmem (i : Fin m) : Membership.mem (Submodule.span Rat (Set.range padded)) (g i) := by
    choose v hv using fun b => p.normalized (p.slice_addition ht hQ (hf.1 i) (hf.2.2 i) b)
    have hsum : g i = univ.sum (fun b =>
        HSMul.hSMul (f i (b, p.firstColumn) : Rat) (padded (b, v b))) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, padded, mul_ite, mul_zero,
        Finset.sum_ite_eq, mem_univ, ite_true]
      change (f i (x.1, x.2) : Rat) =
        (f i (x.1, p.firstColumn) : Rat) * ((v x.1).val x.2 : Rat)
      exact_mod_cast hv x.1 x.2
    rw [hsum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (b, v b)))
  have hspan : Submodule.span Rat (Set.range g) <= Submodule.span Rat (Set.range padded) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have hind : LinearIndependent Rat g := sign_rows_independent f hf.1 hf.2.1
  have hdim := (finrank_span_eq_card hind).ge.trans (Submodule.finrank_mono hspan)
  simpa only [Fintype.card_fin, Fintype.card_prod, Nat.card_eq_fintype_card] using
    hdim.trans (finrank_range_le_card padded)

/-- If there are k perpendicular sign lines for the chosen transversal,
the maximum number of additions to its tensor with Q is t times k. -/
theorem tensorAdds_max (s : Mask q) (Q : Mat t) (ht : 0 < t) (hQ : IsHadamard Q)
    (k : Nat) (hk : Nat.card (p.pick s).PerpSigns = k) :
    IsGreatest {m : Nat | (p.pick s).TensorAdds Q m} (t * k) := by
  rw [<- hk]
  exact And.intro ((p.pick s).tensorAdds_of_adds hQ (p.pick s).adds_card)
    (fun _ h => (p.pick s).tensorAdds_le ht hQ h)

private theorem tensorAdds_max_over_masks {k : Nat} (Q : Mat t) (ht : 0 < t)
    (hQ : IsHadamard Q)
    (hmax : IsGreatest {m : Nat | Exists fun s : Mask q => (p.pick s).Adds m} k) :
    IsGreatest {m : Nat | Exists fun s : Mask q => (p.pick s).TensorAdds Q m} (t * k) := by
  cases hmax.1
  rename_i s hs
  refine And.intro (Exists.intro s ((p.pick s).tensorAdds_of_adds hQ hs)) ?_
  intro m hm
  cases hm
  rename_i s' hs'
  exact ((p.pick s').tensorAdds_le ht hQ hs').trans
    (Nat.mul_le_mul_left t (hmax.2 (Exists.intro s' (p.pick s').adds_card)))

end Pair

theorem Counterexample.tensorAdds_max {t : Nat} (Q : NearMiss.Mat t) (ht : 0 < t)
    (hQ : IsHadamard Q) :
    IsGreatest {m : Nat | Exists fun s : Mask 8 => (Counterexample.pair.pick s).TensorAdds Q m}
      (8 * t) := by
  rw [Nat.mul_comm]
  have h := Counterexample.failure.2.2.2.2
  have e (m : Nat) := Counterexample.pair.extra_iff (k := m) (standard 8) (standard 8)
  exact Counterexample.pair.tensorAdds_max_over_masks Q ht hQ
    (And.intro ((e 8).mp h.1) (fun m hm => h.2 m ((e m).mpr hm)))

theorem Odd.tensorAdds_max {t : Nat} (Q : Mat t) (ht : 0 < t)
    (hQ : IsHadamard Q) :
    IsGreatest {m : Nat | Exists fun s : Mask 9 => (Odd.pair.pick s).TensorAdds Q m}
      (10 * t) := by
  rw [Nat.mul_comm]
  have h := Odd.failure.2.2.2.2
  have e (m : Nat) := Odd.pair.extra_iff (k := m) (standard 9) (standard 9)
  exact Odd.pair.tensorAdds_max_over_masks Q ht hQ
    (And.intro ((e 10).mp h.1) (fun m hm => h.2 m ((e m).mpr hm)))

end NearMiss.Levels.Completion
