module

public import Switch.Examples

/-! The self-adjoint criterion in the proof of Theorem 2 of Minimum
trades in Hadamard matrices. We represent an even vector modulo constants
by the unique vector in its class which vanishes at a chosen index. -/

@[expose] public section
open Finset
namespace Switch.Binary
variable {n : Nat} {H : Mat n} {M : Bin n} {a : Fin n} {x y : Vec n}

def EvenVec (x : Vec n) : Prop := univ.sum x = 0

def RowParity (M : Bin n) : Prop := forall i j, univ.sum (M i) = univ.sum (M j)

def Parities (M : Bin n) : Prop := And (RowParity M) (RowParity (transpose M))

theorem Parities.transpose (m : Parities M) : Parities (transpose M) :=
  And.intro m.2 m.1

theorem rowParity_iff (M : Bin n) (a : Fin n) :
    RowParity M <-> forall i, EvenVec (D M i a) := by
  have eq : forall u v : F, u + v = 0 <-> u = v := by decide
  simp only [EvenVec, D, Pi.add_apply, sum_add_distrib, eq]
  exact Iff.intro (fun p i => p i a) (fun p i j => (p i).trans (p j).symm)

theorem enc_parities (h : H.IsHadamard) (hn : n % 8 = 4) : Parities (enc H) := by
  let a : Fin n := Fin.mk 0 (by omega)
  exact And.intro ((rowParity_iff _ a).mpr (fun i => D_even h hn i a))
    ((rowParity_iff _ a).mpr (fun i => D_even h.transpose hn i a))

/-- The even vectors vanishing at a. -/
def V (a : Fin n) : Submodule F (Vec n) where
  carrier := {x | And (EvenVec x) (x a = 0)}
  zero_mem' := by simp [EvenVec]
  add_mem' := by
    intro x y hx hy
    change And (EvenVec x) (x a = 0) at hx
    change And (EvenVec y) (y a = 0) at hy
    simp only [EvenVec] at hx hy
    simp [EvenVec, sum_add_distrib, hx.1, hy.1, hx.2, hy.2]
  smul_mem' := by
    intro c x hx
    change And (EvenVec x) (x a = 0) at hx
    simp only [EvenVec] at hx
    simp [EvenVec, <- mul_sum, hx.1, hx.2]

def classOf (hn : n % 8 = 4) (a : Fin n) (x : Vec n) (hx : EvenVec x) : V a :=
  Subtype.mk (fun i => x i + x a) (by
    have nc : (n : F) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
    change univ.sum x = 0 at hx
    change And (EvenVec (fun i => x i + x a)) (x a + x a = 0)
    simp [EvenVec, sum_add_distrib, hx, sum_const, nsmul_eq_mul, nc])

theorem classOf_eq_iff (hn : n % 8 = 4) (a : Fin n) (hx : EvenVec x) (hy : EvenVec y) :
    classOf hn a x hx = classOf hn a y hy <-> exists c : F, forall i, x i = y i + c := by
  constructor
  case mp =>
    intro e
    refine Exists.intro (y a + x a) (fun i => ?_)
    have t : x i + x a = y i + y a := congrArg (fun z : V a => z.val i) e
    rw [<- add_assoc, <- t, add_assoc, twice, add_zero]
  case mpr =>
    intro h
    cases h
    rename_i c e
    apply Subtype.ext
    funext i
    change x i + x a = y i + y a
    rw [e, e, add_add_add_comm, twice, add_zero]

theorem classOf_val (hn : n % 8 = 4) (z : V a) :
    classOf hn a z.val z.property.1 = z := by
  apply Subtype.ext
  funext i
  exact (congrArg (fun t => z.val i + t) z.property.2).trans (add_zero _)

def pairing (x y : V a) : F := dotProduct x.val y.val

theorem pairing_comm (u v : V a) : pairing u v = pairing v u :=
  dotProduct_comm _ _

theorem dot_classOf (hn : n % 8 = 4) (a : Fin n) (hx : EvenVec x) (hy : EvenVec y) :
    dotProduct (classOf hn a x hx).val y = dotProduct x y := by
  change dotProduct (x + fun _ => x a) y = _
  rw [add_dotProduct]
  change univ.sum y = 0 at hy
  simp only [dotProduct, <- mul_sum, hy, mul_zero, add_zero]

theorem pairing_classOf (hn : n % 8 = 4) (a : Fin n) (hx : EvenVec x) (hy : EvenVec y) :
    pairing (classOf hn a x hx) (classOf hn a y hy) = dotProduct x y := by
  unfold pairing
  rw [dot_classOf hn a hx (classOf hn a y hy).property.1, dotProduct_comm,
    dot_classOf hn a hy hx, dotProduct_comm]

/-- Matrix multiplication before passing to classes. -/
def act (M : Bin n) (x : Vec n) : Vec n := Matrix.mulVec (Matrix.of M) x

theorem dot_act (M : Bin n) (x y : Vec n) :
    dotProduct x (act M y) = dotProduct (act (transpose M) x) y := by
  rw [act, Matrix.dotProduct_mulVec, <- Matrix.mulVec_transpose]
  rfl

theorem act_const (m : RowParity M) (a : Fin n) (c : F) :
    act M (fun _ => c) = fun _ => univ.sum (M a) * c := by
  funext i
  change dotProduct (M i) (fun _ => c) = _
  rw [dotProduct, <- sum_mul, m i a]

theorem act_even (m : RowParity (transpose M)) (hx : EvenVec x) : EvenVec (act M x) := by
  by_cases h : Nonempty (Fin n)
  case pos =>
    let a := Classical.choice h
    unfold EvenVec at *
    rw [<- one_dotProduct, dot_act]
    change dotProduct (act (transpose M) (fun _ => 1)) x = 0
    rw [act_const m a, dotProduct, <- mul_sum, hx, mul_zero]
  case neg =>
    have := not_nonempty_iff.mp h
    simp [EvenVec]

/-- The induced operator on even vectors modulo constants. -/
def induced (hn : n % 8 = 4) (a : Fin n) (m : Parities M) : Module.End F (V a) where
  toFun z := classOf hn a (act M z.val) (act_even m.2 z.property.1)
  map_add' u v := by
    apply Subtype.ext
    funext i
    change act M (u.val + v.val) i + act M (u.val + v.val) a =
      (act M u.val i + act M u.val a) + (act M v.val i + act M v.val a)
    simp only [act, Matrix.mulVec_add, Pi.add_apply]
    exact add_add_add_comm _ _ _ _
  map_smul' c u := by
    apply Subtype.ext
    funext i
    change act M (HSMul.hSMul c u.val) i + act M (HSMul.hSMul c u.val) a =
      c * (act M u.val i + act M u.val a)
    simp only [act, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_add]

theorem induced_classOf (hn : n % 8 = 4) (a : Fin n) (m : Parities M) (hx : EvenVec x) :
    induced hn a m (classOf hn a x hx) = classOf hn a (act M x) (act_even m.2 hx) := by
  apply (classOf_eq_iff hn a (act_even m.2 (classOf hn a x hx).property.1) (act_even m.2 hx)).mpr
  refine Exists.intro (univ.sum (M a) * x a) (fun i => ?_)
  change act M (x + fun _ => x a) i = _
  have add (v w : Vec n) : act M (v + w) = act M v + act M w :=
    Matrix.mulVec_add _ _ _
  rw [add, act_const m.1 a]
  rfl

def Adjoint (T U : Module.End F (V a)) : Prop :=
  forall x y, pairing x (T y) = pairing (U x) y

theorem transpose_adjoint (hn : n % 8 = 4) (a : Fin n) (m : Parities M) :
    Adjoint (induced hn a m) (induced hn a m.transpose) := by
  intro u v
  rw [<- classOf_val hn u, <- classOf_val hn v, induced_classOf, induced_classOf,
    pairing_classOf, pairing_classOf, dot_act]

/-- The classes of e_i + e_a detect each coordinate of a representative. -/
def twoVec (i a : Fin n) : Vec n := Pi.single i 1 + Pi.single a 1

theorem twoVec_even (i a : Fin n) : EvenVec (twoVec i a) := by
  simp [EvenVec, twoVec, sum_add_distrib, Pi.single_apply]

def twoClass (hn : n % 8 = 4) (a i : Fin n) : V a :=
  classOf hn a _ (twoVec_even i a)

theorem twoClass_pair (hn : n % 8 = 4) (i : Fin n) (v : V a) :
    pairing (twoClass hn a i) v = v.val i := by
  rw [pairing, twoClass, dot_classOf hn a _ v.property.1]
  simp [twoVec, add_dotProduct, single_dotProduct, v.property.2]

theorem twoClass_ext (hn : n % 8 = 4) {u v : V a}
    (e : forall i, pairing (twoClass hn a i) u = pairing (twoClass hn a i) v) : u = v := by
  apply Subtype.ext
  funext i
  simpa only [twoClass_pair] using e i

theorem pairing_nondegenerate (hn : n % 8 = 4) (v : V a)
    (e : forall u, pairing u v = 0) : v = 0 := by
  apply Subtype.ext
  funext i
  exact (twoClass_pair hn i v).symm.trans (e _)

/-- Testing on pairs suffices in both arguments, by moving the first
operator across the pairing and using coordinate separation twice. -/
theorem adjoint_ext (hn : n % 8 = 4) {T U S W : Module.End F (V a)}
    (ht : Adjoint T S) (hu : Adjoint U W)
    (e : forall i j, pairing (twoClass hn a i) (T (twoClass hn a j)) =
      pairing (twoClass hn a i) (U (twoClass hn a j))) : T = U := by
  have eq (i) : S (twoClass hn a i) = W (twoClass hn a i) := by
    apply twoClass_ext hn
    intro j
    rw [pairing_comm, <- ht, e i j, hu, pairing_comm]
  apply LinearMap.ext
  intro x
  apply twoClass_ext hn
  intro i
  rw [ht, hu, eq]

theorem Adjoint.symm {T U : Module.End F (V a)} (h : Adjoint T U) : Adjoint U T := by
  intro x y
  rw [pairing_comm, <- h, pairing_comm]

theorem Adjoint.comp {T U S W : Module.End F (V a)} (ht : Adjoint T S)
    (hu : Adjoint U W) : Adjoint (T.comp U) (W.comp S) := by
  intro x y
  rw [LinearMap.comp_apply, ht, hu, LinearMap.comp_apply]

theorem act_twoVec (M : Bin n) (i a : Fin n) :
    act (transpose M) (twoVec i a) = D M i a := by
  rw [act, twoVec, Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

/-- The matrix coefficients of the induced M N^T on pair classes. -/
theorem pair_coefficient {N : Bin n} (hn : n % 8 = 4) (a : Fin n)
    (m : Parities M) (p : Parities N) (i j : Fin n) :
    pairing (twoClass hn a i)
      (induced hn a m (induced hn a p.transpose (twoClass hn a j))) =
      dotProduct (D M i a) (D N j a) := by
  rw [transpose_adjoint hn a m, twoClass, twoClass, induced_classOf, induced_classOf,
    pairing_classOf, act_twoVec, act_twoVec]

theorem enc_right_inverse (h : H.IsHadamard) (hn : n % 8 = 4) (a : Fin n) :
    (induced hn a (enc_parities h hn)).comp
      (induced hn a (enc_parities h hn).transpose) = LinearMap.id := by
  have adj := transpose_adjoint hn a (enc_parities h hn)
  have idAdj : Adjoint (LinearMap.id : Module.End F (V a)) LinearMap.id := fun _ _ => rfl
  apply adjoint_ext hn (adj.comp adj.symm) idAdj
  intro i j
  rw [LinearMap.comp_apply, pair_coefficient hn a (enc_parities h hn) (enc_parities h hn),
    LinearMap.id_apply, twoClass, twoClass, pairing_classOf]
  by_cases ia : i = a
  case pos => simp [ia, twoVec]
  by_cases ja : j = a
  case pos => simp [ja, twoVec]
  by_cases ij : i = j
  case pos =>
    subst j
    rw [square_sum, D_even h hn, square_sum]
    exact (twoVec_even _ _).symm
  rw [gram h hn ia ja ij]
  simp [twoVec, ij, ia, Ne.symm ja]

theorem enc_left_inverse (h : H.IsHadamard) (hn : n % 8 = 4) (a : Fin n) :
    (induced hn a (enc_parities h hn).transpose).comp
      (induced hn a (enc_parities h hn)) = LinearMap.id :=
  enc_right_inverse h.transpose hn a

theorem enc_isometry (h : H.IsHadamard) (hn : n % 8 = 4) (a : Fin n) (u v : V a) :
    pairing (induced hn a (enc_parities h hn) u) (induced hn a (enc_parities h hn) v) =
      pairing u v := by
  rw [transpose_adjoint hn a (enc_parities h hn)]
  exact congrArg (fun z => pairing z v) (LinearMap.congr_fun (enc_left_inverse h hn a) u)

/-- The bilinear test on all classes is exactly the symmetry in Good,
once the row and column parities are fixed. -/
theorem self_adjoint_iff (hn : n % 8 = 4) (a : Fin n) (m : Parities M)
    (p : Parities (enc H)) :
    let T := (induced hn a m).comp (induced hn a p.transpose)
    Adjoint T T <-> Good H a M := by
  intro T
  have adj := (transpose_adjoint hn a m).comp (transpose_adjoint hn a p).symm
  have coeff (i j) : pairing (twoClass hn a i) (T (twoClass hn a j)) = form H a M i j :=
    pair_coefficient hn a m p i j
  constructor
  case mp =>
    intro self
    refine And.intro ((rowParity_iff _ a).mp m.1) (fun i j => ?_)
    rw [<- coeff, self, pairing_comm, coeff]
  case mpr =>
    intro g
    have eq := adjoint_ext hn adj adj.symm (by
      intro i j
      rw [adj.symm, pairing_comm (T (twoClass hn a i)), coeff, coeff, g.2])
    rw [<- eq] at adj
    exact adj

theorem span_parities (h : H.IsHadamard) (hn : n % 8 = 4)
    (m : Membership.mem (span H) M) : Parities M := by
  let a : Fin n := Fin.mk 0 (by omega)
  have r : Good H a M := span_good h hn a m
  have c : Good (Matrix.transpose H) a (transpose M) :=
    span_good h.transpose hn a (span_transpose m)
  exact And.intro ((rowParity_iff _ a).mpr r.1) ((rowParity_iff _ a).mpr c.1)

/-- For arbitrary binary M, membership in the rectangular span is
equivalent to constant row and column parities and self-adjointness
of the operator induced by M N^T, where N encodes H. -/
theorem span_iff_self_adjoint (h : H.IsHadamard) (hn : n % 8 = 4) (a : Fin n) (M : Bin n) :
    Membership.mem (span H) M <-> exists m : Parities M,
      let T := (induced hn a m).comp (induced hn a (enc_parities h hn).transpose)
      Adjoint T T := by
  constructor
  case mp =>
    intro hm
    exact Exists.intro (span_parities h hn hm)
      ((self_adjoint_iff hn a _ (enc_parities h hn)).mpr (span_good h hn a hm))
  case mpr =>
    intro e
    cases e
    rename_i m self
    rw [span_eq h hn, <- generated h hn a]
    exact (self_adjoint_iff hn a m (enc_parities h hn)).mp self

end Switch.Binary
