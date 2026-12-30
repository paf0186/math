import Eight.StarBands

/- Young 2612.10047, Section 6.2. -/
noncomputable section
namespace Young.Eight.Rows.Star
open Second OddPart Matrix Finset
open scoped Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n a b q L R Q l u w : Nat}

def Witness (n : Nat) (E : I -> I -> Prop) : Prop :=
  Exists fun A : Mat I => Entries A /\ A*A^T = (n : Real) .* (1 : Mat I) /\
    forall i j, A i j <> 0 <-> E i j

theorem Witness.change {E : I -> I -> Prop} {F : J -> J -> Prop}
    (h : Witness n E) (e : Equiv J I) (eq : forall i j, E (e i) (e j) <-> F i j) :
    Witness n F := by
  cases h with | intro A ha =>
  refine Exists.intro (A.submatrix e e) (And.intro (fun i j => ha.1 _ _)
    (And.intro ?_ (fun i j => (ha.2.2 _ _).trans (eq i j))))
  rw [transpose_submatrix, submatrix_mul_equiv, ha.2.1]
  change (n : Real) .* ((1 : Mat I).submatrix e e) = _
  rw [submatrix_one_equiv]

def halves (I : Type) : Equiv (Prod Bool I) (Sum I I) where
  toFun p := if p.1 then .inr p.2 else .inl p.2
  invFun := Sum.elim (fun x => (false,x)) (fun x => (true,x))
  left_inv := by intro (s,x); cases s <;> rfl
  right_inv := by rintro (x|x) <;> rfl

def layer (D T : I -> I -> Prop) (x y : Prod Bool I) :=
  if x.1 = y.1 then D x.2 y.2 else T x.2 y.2

theorem layers {A B : Mat I} {D T : I -> I -> Prop}
    (ae : Entries A) (be : Entries B)
    (ag : A*A^T = (a : Real) .* (1 : Mat I)) (bg : B*B^T = (b : Real) .* (1 : Mat I))
    (ha : 0 < a) (hb : 0 < b) (hn : a+b = n) (comm : A*B = B*A)
    (da : forall i j, A i j <> 0 <-> D i j) (db : forall i j, B i j <> 0 <-> T i j)
    (ds : forall i j, D i j <-> D j i) (ts : forall i j, T i j <-> T j i) :
    Witness n (layer D T) := by
  have raw : Witness n (fun i j => block A B i j <> 0) := by
    refine Exists.intro (block A B) (And.intro ?_ (And.intro ?_ (fun _ _ => Iff.rfl)))
    . rintro (i|i) (j|j)
      . exact ae i j
      . exact be i j
      . exact be j i
      . exact (ae j i).neg
    . rw [<- hn, Nat.cast_add]
      exact blockGram (by positivity) (by positivity) ag bg comm
  apply raw.change (halves I)
  intro (s,i) (t,j)
  cases s <;> cases t
  . exact da i j
  . exact db i j
  . exact (db j i).trans (ts j i)
  . exact (neg_ne_zero.trans (da j i)).trans (ds j i)

abbrev Place (q L R : Nat) := Sum (Prod (Fin q) (Fin L)) (Fin R)
abbrev Row (q L R : Nat) (I : Type) := Prod Bool (Prod (Place q L R) I)

def group : Place q L R -> Option (Fin q) := Sum.elim (fun x => some x.1) (fun _ => none)

def wide (M : I -> Finset I) (x y : Prod (Place q L L) I) :=
  (group x.1 <> group y.1 /\ x.2 = y.2) \/
    (x.1 = y.1 /\ Membership.mem (M x.2) y.2)

def dense (x y : Prod (Place q L R) I) := x.1 <> y.1 /\ x.2 = y.2

def sparse (N : I -> Finset I) (x y : Prod (Place q L R) I) :=
  x.1 = y.1 /\ Membership.mem (N x.2) y.2

structure Band (N : I -> Finset I) (a : Nat) where
  K : Mat I
  fac : Factor K (a : Real)
  support : forall i j, K i j <> 0 <-> Membership.mem (N i) j

namespace Band
variable {N : I -> Finset I} (k : Band N a)

include k in
theorem sym (i j : I) : Membership.mem (N i) j <-> Membership.mem (N j) i := by
  rw [<- k.support, <- k.support]
  exact iff_of_eq (congrArg (fun M : Mat I => M i j <> 0) k.fac.tr.symm)

theorem gram : k.K*k.K^T = (a : Real) .* (1 : Mat I) := by rw [k.fac.tr, k.fac.square]

end Band

theorem unit_ne {x : Real} (h : Membership.mem (unitary Real) x) : x <> 0 :=
  left_ne_zero_of_mul_eq_one (by simpa using h.2 : x*x = 1)

theorem paley {A B : Mat (Fin w)} (h : ConferenceBlocks (a : Real) A B)
    (i j : Sum (Fin w) (Fin w)) : imagPart A B i j <> 0 <-> i <> j := by
  have aa (x y : Fin w) : A x y <> 0 <-> x <> y := by
    constructor
    . rintro nz rfl; exact nz (h.diag _)
    . exact fun ne => unit_ne (h.off x y ne)
  cases i <;> cases j <;> simp [imagPart, aa, unit_ne (h.full _ _)]

theorem thin {A B : Mat (Fin w)} (h : ConferenceBlocks (a : Real) A B)
    {N : I -> Finset I} (k : Band N b) (ha : 0 < a) (hb : 0 < b)
    (nn : a+b = n) (ord : q*L+R = 2*w) :
    Witness n (layer (dense (q:=q) (L:=L) (R:=R)) (sparse N)) := by
  let e : Equiv (Place q L R) (Sum (Fin w) (Fin w)) := Fintype.equivOfCardEq
    (by simp [Place]; omega)
  let C := (imagPart A B).submatrix e e
  have g : Factor C (a : Real) := by
    refine Factor.mk (fun i j => Second.conferenceEntries h (e i) (e j)) ?_ ?_
    . unfold C; rw [transpose_submatrix, (paleyPair h).symm]
    . unfold C
      rw [submatrix_mul_equiv, (paleyPair h).square]
      change (a : Real) .* ((1 : Mat _).submatrix e e) = _
      rw [submatrix_one_equiv]
  have x := g.leftLift I
  have y := k.fac.rightLift (Place q L R)
  apply layers x.entries y.entries (by rw [x.tr, x.square]) (by rw [y.tr, y.square])
    ha hb nn (commute C k.K)
  . intro (p,i) (r,j)
    simp [left, C, dense, paley h, e.injective.eq_iff, Matrix.one_apply, and_comm]
  . intro (p,i) (r,j)
    simp [right, sparse, k.support, Matrix.one_apply]
  . intro i j; simp [dense, eq_comm]
  . intro i j
    exact and_congr eq_comm (k.sym _ _)

def layout (q L : Nat) : Equiv (Place q L L) (Prod (Option (Fin q)) (Fin L)) where
  toFun p := (group p,Sum.elim Prod.snd id p)
  invFun p := match p.1 with
    | none => .inr p.2
    | some i => .inl (i,p.2)
  left_inv := by rintro (p|p) <;> rfl
  right_inv := by intro (i,z); cases i <;> rfl

theorem frame (h : First Q l u) (eq : q+1 = Q) (el : 2*l = L) :
    Exists fun C : Mat (Place q L L) => Entries C /\ C^T = -C /\
      C*C^T = ((q*L : Nat) : Real) .* (1 : Mat _) /\
      forall i j, C i j <> 0 <-> group i <> group j := by
  let f : Equiv (Option (Fin q)) (Fin Q) := Fintype.equivOfCardEq (by simp [eq])
  let g : Equiv (Fin L) (Prod (Fin l) (Fin 2)) :=
    Fintype.equivOfCardEq (by simp; omega)
  let e := (layout q L).trans (f.prodCongr g)
  let U := h.C *K (h.H *K W2)
  have sk : Skew U (q*L) := by
    have t := h.conf.kron ((h.pair.symWeight (Fintype.card_fin _)).kron symW)
    rw [show Q-1 = q by omega, show l*2 = L by omega] at t
    exact t
  let V := U.map fun x => (x : Real)
  have gram : V*V^T = ((q*L : Nat) : Real) .* (1 : Mat _) := by
    apply Matrix.ext
    intro i j
    simpa [V, Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrArg (fun M : Sq _ => (M i j : Real)) sk.gram
  refine Exists.intro (V.submatrix e e) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . intro i j
    rcases sk.entries (e i) (e j) with z | z | z <;>
      simp [V, z, Entry, Unitary.mem_iff]
  . have tr : V^T = -V := by
      apply Matrix.ext
      intro i j
      have t : U j i = -U i j := congrArg (fun M : Sq _ => M i j) sk.tr
      simp [V, t, Matrix.transpose_apply]
    rw [transpose_submatrix, tr]; rfl
  . rw [transpose_submatrix, submatrix_mul_equiv, gram]
    change ((q*L : Nat) : Real) .* ((1 : Mat _).submatrix e e) = _
    rw [submatrix_one_equiv]
  . intro i j
    have nz {x : Int} (hx : Membership.mem (unitary Int) x) : x <> 0 :=
      left_ne_zero_of_mul_eq_one (by simpa using hx.2 : x*x = 1)
    have a := nz (h.pair.had.apply_mem (e i).2.1 (e j).2.1)
    have b := nz (hadW.apply_mem (e i).2.2 (e j).2.2)
    have c : h.C (e i).1 (e j).1 <> 0 <-> group i <> group j := by
      change h.C (f (group i)) (f (group j)) <> 0 <-> _
      have ce := Young.Eight.conferenceEntries h.conf (f (group i)) (f (group j))
      by_cases he : group i = group j
      . simp [he] at ce
        simp [he, ce]
      . rw [ite_eq_right (f.injective.ne he)] at ce
        rcases ce with z | z <;> simp [z,he]
    simp [V, U, a, b, c]

theorem broad (h : First Q l u) (eq : q+1 = Q) (el : 2*l = L)
    {M : I -> Finset I} (k : Band M b) (hb : 0 < b) (hn : q*L+b+1 = n) :
    Witness n (layer (wide (q:=q) (L:=L) M) Eq) := by
  cases frame h eq el with | intro C hc =>
  let D := left I C
  let F := right (Place q L L) k.K
  have x : Entries D := fun i j => (hc.1 i.1 j.1).mul (identityEntries i.2 j.2)
  have y := k.fac.rightLift (Place q L L)
  have a : D^T = -D := by
    unfold D left
    rw [<- kroneckerMap_transpose, hc.2.1, transpose_one, tensorNeg]
  have g : D*D^T = ((q*L : Nat) : Real) .* (1 : Mat _) := by
    unfold D left
    rw [<- kroneckerMap_transpose, transpose_one, <- mul_kronecker_mul, hc.2.2.1,
      smul_kronecker, one_mul, one_kronecker_one]
  have comm : D*F = F*D := commute C k.K
  have gram : (D+F)*(D+F)^T = ((q*L+b : Nat) : Real) .* (1 : Mat _) := by
    have cross : D*F^T + F*D^T = 0 := by
      rw [a, show F^T = F from y.tr, mul_neg, comm, add_neg_cancel]
    rw [transpose_add, add_mul, mul_add, mul_add, <- add_assoc, add_assoc (D*D^T),
      cross, add_zero, g, show F^T = F from y.tr, y.square, Nat.cast_add, add_smul]
  have de (p : Place q L L) (i j : I) : D (p,i) (p,j) = 0 := by
    have z := not_ne_iff.mp (fun h => (hc.2.2.2 p p).mp h rfl)
    simp [D, left, z]
  have en : Entries (D+F) := by
    intro (p,i) (r,j)
    by_cases e : p = r
    . subst r; rw [Matrix.add_apply, de, zero_add]; exact y.entries _ _
    . simpa [F, right, e] using x (p,i) (r,j)
  apply layers en (identityEntries (I:=Prod (Place q L L) I)) gram
    (b:=1) (by simp) (by omega) (by decide) hn (by simp)
  . intro (p,i) (r,j)
    by_cases e : p = r
    . subst r; rw [Matrix.add_apply, de, zero_add]; simp [wide, F, right, k.support]
    . simp [F, right, e, D, left, hc.2.2.2, Matrix.one_apply, wide, and_comm]
  . intro i j; simp [Matrix.one_apply]
  . intro i j
    exact or_congr (and_congr ne_comm eq_comm) (and_congr eq_comm (k.sym _ _))
  . intro i j; exact eq_comm

end Young.Eight.Rows.Star
