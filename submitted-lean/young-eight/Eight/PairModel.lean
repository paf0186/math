import Eight.Rectangles

/- Young 2612.10047, Lemma 5.1(ii). The signs can be retained in
the three-term identity until the final use of the pair degrees. -/
namespace Young.Eight.Rows.Exchange
open OddPart Finset
open scoped Classical

variable {X : Type} [DecidableEq X] {P : Nat -> Vec X -> Prop} {k : Nat}

structure Moves2 (P : Nat -> Vec X -> Prop) (k : Nat) : Prop extends Budget P where
  twice : forall (U : Finset X) a x b y, U.card + 2 = k -> Fresh U [a,x,b,y] ->
    Both P 1 (rect U a x b y + rect U a x b y)
  cube : forall (V : Finset X) a x b y c z, V.card + 3 = k -> Fresh V [a,x,b,y,c,z] ->
    Both P 1 (third V a x b y c z)

def Ends (a x b y : X) : Prop := a <> x /\ a <> b /\ a <> y /\ x <> b /\ x <> y

theorem twiceRect (p : Moves2 P k) {U : Finset X} (hu : U.card + 2 = k)
    {a x b y : X} (ne : Ends a x b y) (avoid : Avoid U [a,x,b,y]) :
    Both P 1 (rect U a x b y + rect U a x b y) := by
  by_cases h : b = y
  . subst y
    rw [show rect U a x b b = 0 by unfold rect; abel, zero_add, <- sub_zero (0 : Vec X)]
    exact Near.refl p.toBudget _ _
  exact p.twice U a x b y hu (And.intro (by simp [h]; unfold Ends at ne; tauto) avoid)

theorem moveRect (p : Moves2 P k) {U V : Finset X} (hu : U.card + 2 = k)
    (hv : V.card + 2 = k) {a x b y : X} (ne : Ends a x b y)
    (u : Avoid U [a,x,b,y]) (v : Avoid V [a,x,b,y]) :
    Near P k (rect U a x b y) (rect V a x b y) := by
  by_cases h : b = y
  . subst y
    simp only [show forall T : Finset X, rect T a x b b = 0 by intro T; unfold rect; abel]
    exact Near.refl p.toBudget _ _
  refine Near.raise p.toBudget (show 1*U.card <= k by omega)
    (walk p.toBudget (fun T => rect T a x b y) [a,x,b,y] U.card 1 ?_
      rfl (by omega) u v)
  intro W c z hw cz wc wz hc hz
  apply p.cube W a x b y c z (by omega)
  simp [Avoid, or_imp, forall_and] at hc hz
  unfold Ends at ne
  simp [Fresh, or_imp, forall_and, h, cz, wc, wz]
  tauto

theorem swapRect (U : Finset X) (a x b y : X) : rect U a x b y = rect U b y a x := by
  simp only [rect, insert_comm]
  abel

structure Roots (X : Type) where
  o : X
  j : X
  l : X
  oj : o <> j
  ol : o <> l
  jl : j <> l

namespace Roots
variable (r : Roots X)

def pole (a : X) := if a = r.j then r.l else r.j

def offset (U : Finset X) (a : X) : Vec X :=
  if a = r.j then 0 else rect U r.o r.j a r.l

def model (U : Finset X) (a b : X) : Vec X :=
  rect U r.o a b (r.pole a) + r.offset U a

theorem symm (U : Finset X) (a b : X) : r.model U a b = r.model U b a := by
  by_cases ha : a = r.j <;> by_cases hb : b = r.j <;>
    simp only [model, pole, offset, ha, hb, ite_true, ite_false, rect, insert_comm] <;> abel

theorem valid {a b : X} (oa : r.o <> a) (ob : r.o <> b) (ab : a <> b) :
    Ends r.o a b (r.pole a) := by
  unfold Ends pole
  split
  . subst a
    exact And.intro oa (And.intro ob (And.intro r.ol (And.intro ab r.jl)))
  . exact And.intro oa (And.intro ob (And.intro r.oj (And.intro ab (by assumption))))

theorem avoidPole {U : Finset X} {a b : X} (h : Avoid U [r.o,r.j,r.l,a,b]) :
    Avoid U [r.o,a,b,r.pole a] := by
  simp [Avoid, or_imp, forall_and, pole] at *
  split <;> tauto

omit [DecidableEq X] in
theorem validOff {a : X} (oa : r.o <> a) (aj : a <> r.j) : Ends r.o r.j a r.l :=
  And.intro r.oj (And.intro oa (And.intro r.ol (And.intro aj.symm r.jl)))

theorem moveOff (p : Moves2 P k) {U V : Finset X} (hu : U.card + 2 = k)
    (hv : V.card + 2 = k) {a : X} (oa : r.o <> a) (u : Avoid U [r.o,r.j,a,r.l])
    (v : Avoid V [r.o,r.j,a,r.l]) : Near P k (r.offset U a) (r.offset V a) := by
  unfold offset
  split
  . exact Near.refl p.toBudget _ _
  . exact moveRect p hu hv (r.validOff oa (by assumption)) u v

theorem twiceModel (p : Moves2 P k) {U : Finset X} (hu : U.card + 2 = k)
    {a b : X} (oa : r.o <> a) (ob : r.o <> b) (ab : a <> b)
    (u : Avoid U [r.o,r.j,r.l,a,b]) :
    Both P 2 (r.model U a b + r.model U a b) := by
  have first := twiceRect p hu (r.valid oa ob ab) (r.avoidPole u)
  have second : Both P 1 (r.offset U a + r.offset U a) := by
    unfold offset
    split
    . rw [zero_add, <- sub_zero (0 : Vec X)]
      exact Near.refl p.toBudget _ _
    . apply twiceRect p hu (r.validOff oa (by assumption))
      simp [Avoid, or_imp, forall_and] at *
      tauto
  unfold model Both
  rw [add_add_add_comm, neg_add]
  exact And.intro (p.add first.1 second.1) (p.add first.2 second.2)

variable [Fintype X]

def Data (T : X -> X -> Vec X) (k : Nat) : Prop :=
  forall a b, a <> b ->
    if r.o = a \/ r.o = b then T a b + T b a = 0 else
      Exists fun U : Finset X => U.card + 2 = k /\ Avoid U [r.o,r.j,r.l,a,b] /\
        T a b + T b a = r.model U a b

theorem make (p : Moves2 P k) (hk : 3 <= k) (room : k+3 <= Fintype.card X) :
    Exists fun T : X -> X -> Vec X => r.Data T k /\
      forall a b, T a a = 0 /\ Both P 2 (T a b + T a b) := by
  have sets (a b : X) := chooseSet (k-2) [r.o,r.j,r.l,a,b] (by simp; omega)
  let U (a b : X) := (sets a b).choose
  let e := Fintype.equivFin X
  let T (a b : X) := if r.o = a \/ r.o = b then (0 : Vec X) else
    if e a < e b then r.model (U a b) a b else 0
  have sz (a b : X) : (U a b).card + 2 = k := by
    have h : (U a b).card = k-2 := (sets a b).choose_spec.1
    omega
  refine Exists.intro T (And.intro ?_ ?_)
  . intro a b ab
    by_cases oa : r.o = a
    . simp [T, oa]
    by_cases ob : r.o = b
    . simp [T, ob]
    simp only [oa, ob, or_self, ite_false]
    rcases lt_or_gt_of_ne (e.injective.ne ab) with lt | gt
    . exact Exists.intro (U a b) (And.intro (sz a b)
        (And.intro (sets a b).choose_spec.2 (by simp [T, oa, ob, lt, not_lt.mpr lt.le])))
    . refine Exists.intro (U b a) (And.intro (sz b a) (And.intro ?_ ?_))
      . have h : Avoid (U b a) [r.o,r.j,r.l,b,a] := (sets b a).choose_spec.2
        simp [Avoid, or_imp, forall_and] at *
        tauto
      . simp [T, oa, ob, gt, not_lt.mpr gt.le, r.symm (U b a) b a]
  . intro a b
    refine And.intro (by simp [T]) ?_
    have z : Both P 2 ((0 : Vec X) + 0) := by
      rw [zero_add, <- sub_zero (0 : Vec X)]
      exact Near.refl p.toBudget _ _
    dsimp only [T]
    split
    . exact z
    next h =>
      split
      next lt =>
        exact r.twiceModel p (sz a b) (not_or.mp h).1 (not_or.mp h).2
          (fun h => lt.ne (congrArg e h)) (sets a b).choose_spec.2
      . exact z

variable {T : X -> X -> Vec X}

def pair (T : X -> X -> Vec X) (a b : X) := T a b + T b a

omit [Fintype X] in
theorem realize (p : Moves2 P k) (d : r.Data T k)
    {a b : X} (oa : r.o <> a) (ob : r.o <> b) (ab : a <> b)
    {U V : Finset X} (hu : U.card+2 = k) (hv : V.card+2 = k)
    (u : Avoid U [r.o,a,b,r.pole a]) (v : Avoid V [r.o,r.j,a,r.l]) :
    Near P (2*k) (pair T a b) (rect U r.o a b (r.pole a) + r.offset V a) := by
  have q := d a b ab
  rw [ite_eq_right (not_or.mpr (And.intro oa ob))] at q
  cases q with | intro W h =>
  have w := h.2.1
  rw [pair, h.2.2, model, two_mul]
  refine Near.join p.toBudget (moveRect p h.1 hu (r.valid oa ob ab) (r.avoidPole w) u)
    (r.moveOff p h.1 hv oa ?_ v)
  simp [Avoid, or_imp, forall_and] at w
  simp [Avoid, or_imp, forall_and, w]

theorem gradient (p : Moves2 P k) (d : r.Data T k)
    (hk : 3 <= k) (room : k+3 <= Fintype.card X)
    {a b c : X} (ob : r.o <> b) (oc : r.o <> c)
    (ab : a <> b) (ac : a <> c) {U : Finset X} (hu : U.card+2 = k)
    (u : Avoid U [r.o,a,b,c]) :
    Near P (5*k) (rect U r.o a b c) (pair T a b - pair T a c) := by
  by_cases oa : r.o = a
  . subst a
    have e := d r.o b ab
    have f := d r.o c ac
    rw [ite_eq_left (Or.inl rfl)] at e f
    rw [pair, pair, e, f, show rect U r.o r.o b c = 0 by unfold rect; abel, sub_self]
    exact Near.refl p.toBudget _ _
  cases chooseSet (k-2) [r.o,a,b,c,r.pole a] (by simp; omega) with | intro W hw =>
  cases chooseSet (k-2) [r.o,r.j,a,r.l] (by simp; omega) with | intro V hv =>
  have sw : W.card + 2 = k := by have := hw.1; omega
  have sv : V.card + 2 = k := by have := hv.1; omega
  have w := hw.2
  simp [Avoid, or_imp, forall_and] at w
  have h1 := r.realize p d oa ob ab sw sv (by simp [Avoid, or_imp, forall_and, w]) hv.2
  have h2 := r.realize p d oa oc ac sw sv (by simp [Avoid, or_imp, forall_and, w]) hv.2
  have q := moveRect p hu sw (show Ends r.o a b c by unfold Ends; tauto)
    u (by simp [Avoid, or_imp, forall_and, w])
  have h : Near P (2*k+2*k) (rect W r.o a b c) (pair T a b - pair T a c) := by
    apply (Near.diff p.toBudget h1 h2).flip.congr
    unfold rect
    abel
  exact Near.raise p.toBudget (by omega) (Near.chain p.toBudget q h)

theorem cross (p : Moves2 P k) (d : r.Data T k)
    (hk : 3 <= k) (room : k+3 <= Fintype.card X)
    {U : Finset X} {a x b y : X} (hu : U.card+2 = k) (u : Fresh U [a,x,b,y])
    (ob : r.o <> b) (oy : r.o <> y) :
    Near P (11*k) (rect U a x b y)
      (-(pair T a b - pair T x b - pair T a y + pair T x y)) := by
  cases chooseSet (k-2) [a,x,b,y,r.o] (by simp; omega) with | intro W hw =>
  have sz : W.card + 2 = k := by have := hw.1; omega
  have w := hw.2
  have nd := u.1
  simp [Avoid, or_imp, forall_and] at w
  simp at nd
  have h1 := r.gradient p d hk room ob oy nd.1.2.1 nd.1.2.2 sz
    (by simp [Avoid, or_imp, forall_and, w])
  have h2 := r.gradient p d hk room ob oy nd.2.1.1 nd.2.1.2 sz
    (by simp [Avoid, or_imp, forall_and, w])
  have h3 := moveRect p hu sz (show Ends a x b y by unfold Ends; tauto)
    u.2 (by simp [Avoid, or_imp, forall_and, w])
  have h4 : Near P (5*k+5*k) (rect W a x b y)
      (-(pair T a b - pair T x b - pair T a y + pair T x y)) := by
    apply (Near.diff p.toBudget h2 h1).congr
    unfold rect
    abel
  exact Near.raise p.toBudget (by omega) (Near.chain p.toBudget h3 h4)

theorem crossAny (p : Moves2 P k) (d : r.Data T k)
    (hk : 3 <= k) (room : k+3 <= Fintype.card X)
    {U : Finset X} {a x b y : X} (hu : U.card+2 = k) (u : Fresh U [a,x,b,y]) :
    Near P (11*k) (rect U a x b y)
      (-(pair T a b - pair T x b - pair T a y + pair T x y)) := by
  by_cases h : r.o = b \/ r.o = y
  . have nd := u.1
    simp at nd
    have swapped : Fresh U [b,y,a,x] := by
      simp [Fresh, or_imp, forall_and] at u
      simp [Fresh, or_imp, forall_and]
      grind
    have hx : r.o <> x := by grind
    have ha : r.o <> a := by grind
    apply (r.cross p d hk room hu swapped ha hx).congr
    rw [swapRect U a x b y]
    unfold pair
    abel
  exact r.cross p d hk room hu u (not_or.mp h).1 (not_or.mp h).2

end Roots
end Young.Eight.Rows.Exchange
