import Eight.CycleMoves

/- Young 2612.10047, Section 7.2. -/
noncomputable section
namespace Young.Eight.Rows.Cycles
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {n m t : Nat}

def push (e : Equiv X Y) (f : Counts X) : Counts Y := fun q => f (fun x => q (e x))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem push_add (e : Equiv X Y) (f g : Counts X) : push e (f+g) = push e f + push e g := rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem push_sub (e : Equiv X Y) (f g : Counts X) : push e (f-g) = push e f - push e g := rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem push_atom (e : Equiv X Y) (p : X -> Prop) :
    push e (atom p) = atom (fun y => p (e.symm y)) := by
  have eq (q : X -> Prop) (s : Y -> Prop) :
      q = (fun x => s (e x)) <-> (fun y => q (e.symm y)) = s := by
    constructor
    . intro h; rw [h]; simp
    . intro h; rw [<- h]; simp
  funext s
  simp only [push, atom, eq p s, eq (fun x => Not (p x)) s]

theorem push_units (e : Equiv X Y) {f : Counts X} (h : Units n m t f) :
    Units n m t (push e f) := by
  cases h with | intro p hp =>
  let q := fun i y => p i (e.symm y)
  refine Exists.intro q (And.intro (hp.1.embed e.toEmbedding ?_) ?_)
  . intro i y
    constructor
    . intro hit
      exact Exists.intro _ (And.intro (e.apply_symm_apply y) hit)
    . intro hit
      cases hit with | intro x hx =>
      change p i (e.symm y)
      rw [<- hx.1, Equiv.coe_toEmbedding, e.symm_apply_apply]
      exact hx.2
  . rw [<- hp.2, defect_atoms, defect_atoms]
    funext s
    simp only [push, Finset.sum_apply]
    exact sum_congr rfl fun i _ => (congrFun (push_atom e (p i)) s).symm

theorem push_both (e : Equiv X Y) {f : Counts X} (h : Both (Units n m) t f) :
    Both (Units n m) t (push e f) :=
  And.intro (push_units e h.1) (push_units e h.2)

omit [DecidableEq X] in
theorem anti_add (f g : Vec X) : antisym (f+g) = antisym f + antisym g := by
  funext p
  simp only [antisym, Pi.add_apply]
  abel

omit [DecidableEq X] in
theorem anti_sub (f g : Vec X) : antisym (f-g) = antisym f - antisym g := by
  funext p
  simp only [antisym, Pi.sub_apply]
  abel

def point (U : Finset X) := antisym (basis U)

theorem point_eq (U : Finset X) : point U = atom (fun x => Membership.mem U x) := by
  funext s
  have pos : U = univ.filter s <-> (fun x => Membership.mem U x) = s := by
    simp [Finset.ext_iff, funext_iff]
  have neg : U = (univ.filter fun x => Not (s x)) <->
      (fun x => Not (Membership.mem U x)) = s := by
    simp only [Finset.ext_iff, funext_iff, mem_filter, mem_univ, true_and, eq_iff_iff]
    apply forall_congr'; intro x; tauto
  simp only [point, antisym, basis, atom, pos, neg]

theorem push_point (e : Equiv X Y) (U : Finset X) :
    push e (point U) = point (U.map e.toEmbedding) := by
  rw [point_eq, point_eq, push_atom]
  congr 1
  funext y
  simp

theorem as_point (U : Finset X) : antisym (basis U) = point U := rfl

theorem push_rect (e : Equiv X Y) (U : Finset X) (a r b y : X) :
    push e (antisym (rect U a r b y)) =
      antisym (rect (U.map e.toEmbedding) (e a) (e r) (e b) (e y)) := by
  simp only [rect, anti_add, anti_sub, push_add, push_sub, as_point, push_point,
    map_insert, Equiv.coe_toEmbedding]

theorem push_third (e : Equiv X Y) (V : Finset X) (a r b y c z : X) :
    push e (antisym (third V a r b y c z)) =
      antisym (third (V.map e.toEmbedding) (e a) (e r) (e b) (e y) (e c) (e z)) := by
  simp only [third, anti_sub, push_sub, push_rect, map_insert, Equiv.coe_toEmbedding]

omit [Fintype X] in
theorem swap_set {U : Finset X} {a b : X} (ha : Not (Membership.mem U a))
    (hb : Not (Membership.mem U b)) : U.map (Equiv.swap a b).toEmbedding = U := by
  ext x
  rw [mem_map]
  have fix (y : X) (hy : Membership.mem U y) : Equiv.swap a b y = y :=
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h.subst hy)) (fun h => hb (h.subst hy))
  constructor
  . intro h
    cases h with | intro y hy =>
    have eq : y = x := (fix y hy.1).symm.trans hy.2
    exact eq.subst hy.1
  . intro h
    exact Exists.intro x (And.intro h (fix x h))

theorem sets_equiv {U : Finset X} {V : Finset Y} (size : Fintype.card X = Fintype.card Y)
    (card : U.card = V.card) : Exists fun e : Equiv X Y => U.map e.toEmbedding = V := by
  let a : Equiv {x // Membership.mem U x} {y // Membership.mem V y} :=
    Fintype.equivOfCardEq (by simpa using card)
  let b : Equiv {x // Not (Membership.mem U x)} {y // Not (Membership.mem V y)} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, size, card])
  let e := (Equiv.sumCompl (fun x => Membership.mem U x)).symm.trans
    ((Equiv.sumCongr a b).trans (Equiv.sumCompl (fun y => Membership.mem V y)))
  refine Exists.intro e (eq_of_subset_of_card_le ?_ (by simp [card]))
  intro y hy
  cases mem_map.mp hy with | intro x hx =>
  rw [<- hx.2]
  simp [e, Equiv.sumCompl, hx.1]

theorem extend {U : Finset X} {V : Finset Y} (size : Fintype.card X = Fintype.card Y)
    (card : U.card = V.card) {xs : List X} {ys : List Y}
    (hx : Fresh U xs) (hy : Fresh V ys) (len : xs.length = ys.length) :
    Exists fun e : Equiv X Y => U.map e.toEmbedding = V /\ xs.map e = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | cons => simp at len
    | nil =>
      cases sets_equiv size card with | intro e he =>
      exact Exists.intro e (And.intro he rfl)
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have dx := List.nodup_cons.mp hx.1
      have dy := List.nodup_cons.mp hy.1
      have fx : Fresh U xs := And.intro dx.2 fun z hz => hx.2 z (List.mem_cons_of_mem _ hz)
      have fy : Fresh V ys := And.intro dy.2 fun z hz => hy.2 z (List.mem_cons_of_mem _ hz)
      cases ih fx fy (by simpa using len) with | intro e he =>
      have ex : Not (Membership.mem V (e x)) := by
        rw [<- he.1]
        simpa using hx.2 x (by simp)
      have ny := hy.2 y (by simp)
      let s := Equiv.swap (e x) y
      refine Exists.intro (e.trans s) (And.intro ?_ ?_)
      . rw [show (e.trans s).toEmbedding = e.toEmbedding.trans s.toEmbedding from rfl,
          <- Finset.map_map, he.1]
        exact swap_set ex ny
      . have ne : Not (Membership.mem ys (e x)) := by rw [<- he.2]; simpa using dx.1
        simp only [List.map_cons, Equiv.coe_trans, Function.comp_apply]
        rw [<- List.map_map, he.2]
        have fix : ys.map s = ys := by
          apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
          intro z hz
          exact Equiv.swap_apply_of_ne_of_ne (fun h => ne (h.subst hz))
            (fun h => dy.1 (h.subst hz))
        simp [s, show ys.map (Equiv.swap (e x) y) = ys from fix]

theorem any_third {U : Finset X} {V : Finset Y} {a r b y c z : X} {i j l o p q : Y}
    (size : Fintype.card X = Fintype.card Y) (card : U.card = V.card)
    (hx : Fresh U [a,r,b,y,c,z]) (hy : Fresh V [i,j,l,o,p,q])
    (h : Both (Units n m) t (antisym (third U a r b y c z))) :
    Both (Units n m) t (antisym (third V i j l o p q)) := by
  cases extend size card hx hy rfl with | intro e he =>
  have eq := he.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
  have w := push_both e h
  rw [push_third, he.1, eq.1, eq.2.1, eq.2.2.1, eq.2.2.2.1, eq.2.2.2.2.1,
    eq.2.2.2.2.2] at w
  exact w

theorem any_double {U : Finset X} {V : Finset Y} {a r b y : X} {i j l o : Y}
    (size : Fintype.card X = Fintype.card Y) (card : U.card = V.card)
    (hx : Fresh U [a,r,b,y]) (hy : Fresh V [i,j,l,o])
    (h : Both (Units n m) t (antisym (rect U a r b y + rect U a r b y))) :
    Both (Units n m) t (antisym (rect V i j l o + rect V i j l o)) := by
  cases extend size card hx hy rfl with | intro e he =>
  have eq := he.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
  have w := push_both e h
  rw [anti_add, push_add, push_rect, he.1, eq.1, eq.2.1, eq.2.2.1, eq.2.2.2, <- anti_add] at w
  exact w

end Young.Eight.Rows.Cycles
