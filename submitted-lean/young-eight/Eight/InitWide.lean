import Eight.InitSupport

/- Young 2612.10047, Sections 4.1 and 4.2. Missing positions in
the diagonal block form the first family of sets. -/
noncomputable section
namespace Young.Eight.Rows.Start
open Finset Matrix OddPart Second
open scoped Classical

variable {q L J v k n Q l u : Nat} {C : Type} [Fintype C] [DecidableEq C]

def group : Place q L J -> Option (Fin q) :=
  Sum.elim (fun x => some x.1) (fun _ => none)

def pos : Place q L L -> Fin L := Sum.elim Prod.snd id

def groupEquiv : Equiv (Place q L L) (Prod (Option (Fin q)) (Fin L)) where
  toFun x := (group x,pos x)
  invFun
    | (some i,a) => .inl (i,a)
    | (none,a) => .inr a
  left_inv := by rintro (p|p) <;> rfl
  right_inv := by
    intro p
    cases p with | mk i a =>
    cases i <;> rfl

def edge (M : Fin L -> Finset (Fin L)) (x y : Place q L L) :=
  group x <> group y \/ Not (Membership.mem (M (pos x)) (pos y))

def wideRel (M : Fin L -> Finset (Fin L)) (i j : Index q L L C) :=
  i.2.2 = j.2.2 /\
    if i.1 = j.1 then edge M i.2.1 j.2.1 else i.2.1 = j.2.1

variable {M : Fin L -> Finset (Fin L)} (r : Layout L J v)

omit [Fintype C] [DecidableEq C] in
theorem wideDistinct (self : forall x, Membership.mem (M x) x) :
    Distinct (wideRel M) (r.firstCol (q:=q) (C:=C)) := by
  intro i j k a b eq
  have posEq := r.match_first eq
  have cha := a.1.symm.trans b.1
  have bit : j.1 = k.1 := by
    have ha := a.2
    have hb := b.2
    have diag : Not (edge M i.2.1 i.2.1) := by simp [edge, self]
    rw [<- posEq] at hb
    split at ha <;> split at hb
    . exact (by grind)
    . rw [<- hb] at ha
      exact (diag ha).elim
    . rw [<- ha] at hb
      exact (diag hb).elim
    . exact (show forall r s t : Bool, r <> s -> r <> t -> s = t by decide) _ _ _
        (by assumption) (by assumption)
  exact Prod.ext bit (Prod.ext posEq cha)

omit [Fintype C] [DecidableEq C] in
theorem wideSeen (M : Fin L -> Finset (Fin L)) (s : Bool) (p : Place q L L) (c : C)
    (x : Label q L v) :
    sees (wideRel M) r.firstCol (s,p,c) x <->
      (Exists fun a => r.first s a = x /\ edge M p a) \/ r.first (!s) p = x := by
  constructor
  . rintro h
    cases h with | intro j hj =>
    have l : r.first j.1 j.2.1 = x := hj.1
    have e : if s = j.1 then edge M p j.2.1 else p = j.2.1 := hj.2.2
    split at e
    next b =>
      exact Or.inl (Exists.intro _ (And.intro (by rw [b]; exact l) e))
    next b =>
      have bit : (!s) = j.1 := by cases s <;> cases j <;> simp_all
      exact Or.inr (by rw [bit, e]; exact l)
  . rintro (h|h)
    . cases h with | intro a ha =>
      exact Exists.intro (s,a,c) (And.intro ha.1 (And.intro rfl (by simp [ha.2])))
    . exact Exists.intro (!s,p,c) (And.intro h (And.intro rfl (by cases s <;> rfl)))

omit [Fintype C] [DecidableEq C] in
theorem wideOrd (M : Fin L -> Finset (Fin L)) (i : Fin q) (s : Bool) (b : Fin L) (c : C) :
    sees (wideRel M) r.firstCol (s,.inl (i,b),c) = ordinary i s b (M b) := by
  funext x
  apply propext
  rw [wideSeen]
  cases x with
  | inr a => simp [Layout.first, Sum.exists, edge, group, ordinary, r.wide_range]
  | inl t =>
    cases t with | mk u z =>
    cases z with | mk j a =>
    cases s <;> cases u <;>
      simp [Layout.first, Sum.exists, edge, group, pos, ordinary, eq_comm]
    all_goals tauto

omit [Fintype C] [DecidableEq C] in
theorem wideExc (M : Fin L -> Finset (Fin L)) (s : Bool) (b : Fin L) (c : C)
    (t : Bool) (i : Fin q) (a : Fin L) :
    sees (wideRel M) r.firstCol (s,.inr b,c) (.inl (t,i,a)) <-> t = s := by
  rw [wideSeen]
  simp [Layout.first, Sum.exists, edge, group, eq_comm]

theorem widePart (nc : Even (Fintype.card C))
    (symm : forall a b, Membership.mem (M a) b <-> Membership.mem (M b) a)
    (sz : forall b, (M b).card = k)
    (mk : Marked n (r.firstCol (q:=q) (C:=C)) (sees (wideRel M) r.firstCol)) :
    Nonempty (Part n k false (r.firstCol (q:=q) (C:=C))) := by
  exact Nonempty.intro (Part.mk (fun _ _ b _ => M b) (fun _ => common sz symm nc)
    _ mk (fun i s b c => wideOrd r M i s b c)
    (fun s b c => Exists.intro s (wideExc r M s b c)))

variable {H : Type} [Fintype H] [DecidableEq H]

theorem zero_count {B : Sq H} (h : Weight B k) (e : Equiv (Fin L) H) (i : H) :
    (univ.filter fun a => B i (e a) = 0).card + k = L := by
  have eq (j : H) : B i j * B i j = if B i j <> 0 then 1 else 0 := by
    rcases h.entries i j with b | b | b <;> simp [b]
  have g : (univ.sum fun j => B i j * B i j) = (k : Int) := by
    simpa [Matrix.mul_apply] using congrArg (fun A : Sq H => A i i) h.gram
  rw [<- e.sum_comp (fun j => B i j * B i j)] at g
  simp only [eq, <- sum_filter, sum_const, nsmul_eq_mul, mul_one] at g
  have c := card_filter_add_card_filter_not (s := univ) (fun a => B i (e a) = 0)
  rw [card_univ, Fintype.card_fin] at c
  have kg : (univ.filter fun a => Not (B i (e a) = 0)).card = k := by
    exact_mod_cast g
  rw [<- kg]
  exact c

def placeEquiv (g : Equiv (Option (Fin q)) (Fin Q))
    (p : Equiv (Fin L) (Prod (Fin l) (Fin 2))) : Equiv (Place q L L) (Position Q l) :=
  groupEquiv.trans ((Equiv.prodCongr g p).trans (Equiv.prodAssoc _ _ _).symm)

def missing (f : First Q l u) (p : Equiv (Fin L) (Prod (Fin l) (Fin 2))) (a : Fin L) :=
  univ.filter fun b => (f.T *K W2) (p a) (p b) = 0

theorem full (f : First Q l u) (g : Equiv (Option (Fin q)) (Fin Q))
    (p : Equiv (Fin L) (Prod (Fin l) (Fin 2))) (i j : Place q L L) :
    (f.core *K W2) (placeEquiv g p i) (placeEquiv g p j) <> 0 <->
      edge (missing f p) i j := by
  let x := p (pos i)
  let y := p (pos j)
  let a := g (group i)
  let b := g (group j)
  have hc := Young.Eight.conferenceEntries f.conf a b
  change (f.core *K W2) ((a,x.1),x.2) ((b,y.1),y.2) <> 0 <-> _
  by_cases e : a = b
  . have t : group i = group j := g.injective e
    rw [ite_eq_left e] at hc
    simp [First.core, e, edge, t, missing, x, y, show f.C b b = 0 by rwa [e] at hc]
  . have t : group i <> group j := mt (congrArg g) e
    rw [ite_eq_right e] at hc
    have c : f.C a b <> 0 := by omega
    have h : f.H x.1 y.1 <> 0 := left_ne_zero_of_mul_eq_one
      (by simpa using (f.pair.had.apply_mem x.1 y.1).1 : f.H x.1 y.1 * f.H x.1 y.1 = 1)
    have w : W2 x.2 y.2 <> 0 := left_ne_zero_of_mul_eq_one
      (by simpa using (hadW.apply_mem x.2 y.2).1 : W2 x.2 y.2 * W2 x.2 y.2 = 1)
    simp [First.core, e, h, c, w, edge, t]

set_option synthInstance.maxSize 512 in
theorem markWide (hn : 0 < n) (f : First Q l u)
    (h : Weight (bordered (f.core *K W2)) n)
    (g : Equiv (Option (Fin q)) (Fin Q)) (p : Equiv (Fin L) (Prod (Fin l) (Fin 2))) :
    Marked n (r.firstCol (q:=q) (C:=C)) (sees (wideRel (missing f p)) r.firstCol) := by
  let H := Position Q l
  let e := placeEquiv g p
  let iso : Equiv (Index q L L C) (Prod (Sum H H) C) :=
    (Equiv.prodAssoc Bool (Place q L L) C).symm.trans
      (Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl Bool) e).trans (halves H)) (Equiv.refl C))
  let A := bordered (f.core *K W2) *K (1 : Sq C)
  have w : Weight A n := by simpa only [mul_one] using h.kron (symOne (I:=C)).toWeight
  let W := A.map fun z => (z : Real)
  have entries : Entries W := by
    intro i j
    rcases w.entries i j with z | z | z <;> simp [W, Entry, z, Unitary.mem_iff]
  have gram : W*W^T = (n : Real) .* (1 : Mat (Prod (Sum H H) C)) := by
    ext i j
    simpa [W, Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrArg (fun M : Sq (Prod (Sum H H) C) => (M i j : Real)) w.gram
  refine markMatrix hn entries gram iso ?_ (wideDistinct r ?_)
  . intro i j
    cases i with | mk s a =>
    cases j with | mk t b =>
    cases a with | mk x c =>
    cases b with | mk y d =>
    have mat := full f g p x y
    have same : e x = e y <-> x = y := e.injective.eq_iff
    change (f.core *K W2) (e x) (e y) <> 0 <-> _ at mat
    cases s <;> cases t <;>
      simp only [W, A, map_apply, Int.cast_eq_zero, ne_eq, Int.cast_mul, mul_eq_zero,
        kroneckerMap_apply, iso, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.prodAssoc_symm_apply, halves, Bool.false_eq_true, ite_false, ite_true, bordered,
        wideRel] <;> simp [Matrix.one_apply, same, <- mat, and_comm]
  . intro x
    simp only [missing, mem_filter, mem_univ, true_and]
    exact missingPair f.pair.skew (p x).1 (p x).2 (p x).2

theorem firstPart (hn : 0 < n) (f : First Q l u)
    (h : Weight (bordered (f.core *K W2)) n) (ql : q+1 = Q) (ll : 2*l = L)
    (lo : u+1 <= L) (odd : Odd u) (nc : Even (Fintype.card C)) :
    Nonempty (Part n (u+1) false (r.firstCol (q:=q) (C:=C))) := by
  let g : Equiv (Option (Fin q)) (Fin Q) := Fintype.equivOfCardEq (by simp [ql])
  let p : Equiv (Fin L) (Prod (Fin l) (Fin 2)) := Fintype.equivOfCardEq
    (by simp; omega)
  refine widePart r nc ?_ ?_ (markWide r hn f h g p)
  . intro a b
    have eq : (f.T *K W2) (p b) (p a) = -(f.T *K W2) (p a) (p b) :=
      congrArg (fun M : Sq (Prod (Fin l) (Fin 2)) => M (p a) (p b)) (f.pair.skew.kron symW).tr
    simp only [missing, mem_filter, mem_univ, true_and, eq, neg_eq_zero]
  . intro b
    have c := zero_count (f.pair.skew.toWeight.kron symW.toWeight) p (p b)
    rw [Nat.odd_iff] at odd
    unfold missing
    omega

end Young.Eight.Rows.Start
