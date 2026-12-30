module

public import Levels.Completion.Failure
public import Levels.Completion.Normal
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

/-- A family of pairwise orthogonal sign rows perpendicular to the tensor
of a square factor and the retained rows. -/
def TensorAddsTo {I J : Type} [Fintype J] {t : Nat} (R : Matrix I J Int)
    (Q : Mat t) (m : Nat) :=
  Exists fun f : Fin m -> Prod (Fin t) J -> Int =>
    And (forall i, Signs (f i))
      (And (forall i j, Ne i j -> dotProduct (f i) (f j) = 0)
        (forall i r, dotProduct ((Matrix.kronecker Q R) r) (f i) = 0))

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
  TensorAddsTo (Matrix.of p.keep) Q m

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

private theorem sign_mul {x y : Int} (hx : Sign x) (hy : Sign y) : Sign (x * y) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [Sign, hx, hy]

/-- A common column relabeling and signing of words. -/
private def signedWords {I J : Type} (e : Equiv I J) (b : J -> Int)
    (hb : forall j, Sign (b j)) : Equiv (J -> Int) (I -> Int) where
  toFun w i := b (e i) * w (e i)
  invFun w j := b j * w (e.symm j)
  left_inv w := by
    funext j
    simp only [e.apply_symm_apply, <- mul_assoc, sign_sq.mp (hb j), one_mul]
  right_inv w := by
    funext i
    simp only [e.symm_apply_apply, <- mul_assoc, sign_sq.mp (hb (e i)), one_mul]

private theorem signedWords_signs {I J : Type} (e : Equiv I J) (b : J -> Int)
    (hb : forall j, Sign (b j)) (w : J -> Int) :
    Iff (Signs (signedWords e b hb w)) (Signs w) := by
  constructor
  . intro h j
    have hj := sign_mul (hb j) (h (e.symm j))
    simpa only [signedWords, Equiv.coe_fn_mk, e.apply_symm_apply, <- mul_assoc,
      sign_sq.mp (hb j), one_mul] using hj
  . exact fun h i => sign_mul (hb (e i)) (h (e i))

private theorem signedWords_dot {I J : Type} [Fintype I] [Fintype J]
    (e : Equiv I J) (b : J -> Int) (hb : forall j, Sign (b j)) (u v : J -> Int) :
    dotProduct (signedWords e b hb u) (signedWords e b hb v) = dotProduct u v := by
  unfold dotProduct
  rw [<- e.sum_comp (fun j => u j * v j)]
  apply sum_congr rfl
  intro i _
  change (b (e i) * u (e i)) * (b (e i) * v (e i)) = u (e i) * v (e i)
  rw [show (b (e i) * u (e i)) * (b (e i) * v (e i)) =
    (b (e i) * b (e i)) * (u (e i) * v (e i)) by ring, sign_sq.mp (hb (e i)), one_mul]

private theorem signedWords_perp {I J : Type} [Fintype I] [Fintype J]
    (e : Equiv I J) (b : J -> Int) (hb : forall j, Sign (b j))
    (u v : J -> Int) {a : Int} (ha : Sign a) :
    Iff (dotProduct (HSMul.hSMul a (signedWords e b hb u)) (signedWords e b hb v) = 0)
      (dotProduct u v = 0) := by
  rw [smul_dotProduct, signedWords_dot, smul_eq_mul]
  have hne : Ne a 0 := by rcases ha with h | h <;> omega
  exact Iff.intro (fun h => (mul_eq_zero.mp h).resolve_left hne)
    (fun h => by rw [h, mul_zero])

namespace Normal

variable {n q t m : Nat} {X : Mat n} (z : Normal X q) (s : Mask q)

/-- The chosen rows of the original matrix, in their original column labels. -/
def retained : Matrix (Idx q) (Fin n) Int :=
  Matrix.of fun i => X (z.r (shuffle s (.inl i)))

/-- Perpendicular sign lines in the original labels. The sign is fixed
at the original column corresponding to the first column of the pair. -/
def PerpSigns :=
  {w : Fin n -> Int // And (Signs w)
    (And (forall i, dotProduct (z.retained s i) w = 0) (w (z.c z.p.firstColumn) = 1))}

private def columnSign (j : Fin n) : Int :=
  if z.v j = z.v (z.c z.p.firstColumn) then 1 else -1

private def rowSign (i : Idx q) : Int :=
  if z.u (z.r (shuffle s (.inl i))) = z.v (z.c z.p.firstColumn) then 1 else -1

private theorem columnSign_sign (j : Fin n) : Sign (z.columnSign j) := by
  unfold columnSign
  split
  . exact Or.inl rfl
  . exact Or.inr rfl

private theorem rowSign_sign (i : Idx q) : Sign (z.rowSign s i) := by
  unfold rowSign
  split
  . exact Or.inl rfl
  . exact Or.inr rfl

private theorem retained_signed (i : Idx q) (j : Both q) :
    (z.p.pick s).keep i j =
      z.rowSign s i * (z.columnSign (z.c j) * z.retained s i (z.c j)) := by
  have h := congrFun (congrFun z.form (z.r (shuffle s (.inl i)))) (z.c j)
  rw [Pair.square, label_apply, z.p.picked] at h
  rw [<- h]
  cases hr : z.u (z.r (shuffle s (.inl i))) <;> cases hc : z.v (z.c j) <;>
    cases hfirst : z.v (z.c z.p.firstColumn) <;>
    simp [signed, retained, rowSign, columnSign, hr, hc, hfirst]

private def perpSignsEquiv : Equiv (z.PerpSigns s) (z.p.pick s).PerpSigns := by
  let e := signedWords z.c z.columnSign z.columnSign_sign
  refine e.subtypeEquiv (fun w => ?_)
  have hkeep (i : Idx q) : (z.p.pick s).keep i =
      HSMul.hSMul (z.rowSign s i) (e (z.retained s i)) :=
    funext (z.retained_signed s i)
  have hperp (i : Idx q) : Iff (dotProduct ((z.p.pick s).keep i) (e w) = 0)
      (dotProduct (z.retained s i) w = 0) := by
    rw [hkeep]
    exact signedWords_perp z.c z.columnSign z.columnSign_sign _ _ (z.rowSign_sign s i)
  have hfirst : e w (z.p.pick s).firstColumn = w (z.c z.p.firstColumn) := by
    change z.columnSign (z.c z.p.firstColumn) * w (z.c z.p.firstColumn) = _
    simp [columnSign]
  have hsign : Iff (Signs (e w)) (Signs w) :=
    signedWords_signs z.c z.columnSign z.columnSign_sign w
  change Iff (And (Signs w) (And (forall i, dotProduct (z.retained s i) w = 0) _))
    (And ((z.p.pick s).Addition (e w)) (e w (z.p.pick s).firstColumn = 1))
  simp only [Pair.Addition, hsign, hperp, hfirst, and_assoc]

instance perpSignsFinite : Finite (z.PerpSigns s) :=
  Finite.of_injective _ (z.perpSignsEquiv s).injective

theorem card_perpSigns : Nat.card (z.PerpSigns s) = Nat.card (z.p.pick s).PerpSigns :=
  Nat.card_congr (z.perpSignsEquiv s)

theorem tensorAddsTo_retained_iff (Q : Mat t) :
    Iff (TensorAddsTo (z.retained s) Q m) ((z.p.pick s).TensorAdds Q m) := by
  let c := Equiv.prodCongr (Equiv.refl (Fin t)) z.c
  let b (j : Prod (Fin t) (Fin n)) := z.columnSign j.2
  have hb (j : Prod (Fin t) (Fin n)) : Sign (b j) := z.columnSign_sign j.2
  let e := signedWords c b hb
  let R := Matrix.kronecker Q (z.retained s)
  let K := Matrix.kronecker Q (Matrix.of (z.p.pick s).keep)
  have hkeep (r : Prod (Fin t) (Idx q)) : K r = HSMul.hSMul (z.rowSign s r.2) (e (R r)) := by
    funext j
    change Q r.1 j.1 * (z.p.pick s).keep r.2 j.2 =
      z.rowSign s r.2 * (z.columnSign (z.c j.2) * (Q r.1 j.1 * z.retained s r.2 (z.c j.2)))
    rw [z.retained_signed]
    ring
  have hperp (w : Prod (Fin t) (Fin n) -> Int) (r : Prod (Fin t) (Idx q)) :
      Iff (dotProduct (K r) (e w) = 0) (dotProduct (R r) w = 0) := by
    rw [hkeep]
    exact signedWords_perp c b hb _ _ (z.rowSign_sign s r.2)
  unfold Pair.TensorAdds TensorAddsTo
  apply (Equiv.arrowCongr (Equiv.refl (Fin m)) e).exists_congr
  intro f
  change Iff (And (forall i, Signs (f i))
    (And (forall i j, Ne i j -> dotProduct (f i) (f j) = 0)
      (forall i r, dotProduct (R r) (f i) = 0)))
    (And (forall i, Signs (e (f i)))
      (And (forall i j, Ne i j -> dotProduct (e (f i)) (e (f j)) = 0)
        (forall i r, dotProduct (K r) (e (f i)) = 0)))
  simp only [e, signedWords_signs, signedWords_dot, show forall i r,
    Iff (dotProduct (K r) (signedWords c b hb (f i)) = 0) (dotProduct (R r) (f i) = 0)
    from fun i r => hperp (f i) r]

/-- The tensor row count for the retained rows in the original labels. -/
theorem tensorAdds_max (Q : Mat t) (ht : 0 < t) (hQ : IsHadamard Q)
    (k : Nat) (hk : Nat.card (z.PerpSigns s) = k) :
    IsGreatest {m : Nat | TensorAddsTo (z.retained s) Q m} (t * k) := by
  have h := z.p.tensorAdds_max s Q ht hQ k ((z.card_perpSigns s).symm.trans hk)
  exact And.intro ((z.tensorAddsTo_retained_iff s Q).mpr h.1)
    (fun _ hm => h.2 ((z.tensorAddsTo_retained_iff s Q).mp hm))

end Normal

/-- Every input with perfect row and column matchings admits the tensor
row count for all choices of a common transversal in its original labels. -/
theorem exists_normal_tensorAdds_max {n q t : Nat} {X : Mat n} (hx : IsSign X)
    (hr : Perfect X) (hc : Perfect X.transpose) (hn : n = 4 * q) (hq : 2 <= q)
    (Q : Mat t) (ht : 0 < t) (hQ : IsHadamard Q) :
    Exists fun z : Normal X q => forall s : Mask q,
      IsGreatest {m : Nat | TensorAddsTo (z.retained s) Q m} (t * Nat.card (z.PerpSigns s)) := by
  cases normalize hx hr hc hn hq
  rename_i z
  exact Exists.intro z (fun s => z.tensorAdds_max s Q ht hQ _ rfl)

end NearMiss.Levels.Completion
