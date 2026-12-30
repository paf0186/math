import Eight.InitThin
import Eight.InitOffset

/- Young 2612.10047, Section 4.4. The Paley swap changes the tag,
and each channel translates the paired positions inside their group. -/
noncomputable section
namespace Young.Eight.Rows.Start
open OddPart Second Matrix
open scoped Classical

abbrev Slot (w : Nat) := Sum (Fin w) (Fin w)
def axis {w : Nat} : Slot w -> Fin w := Sum.elim id id

variable {C : Type} {q L J l j w : Nat}

structure Shift (q L J w : Nat) (off : C -> Nat) where
  label : C -> Equiv (Slot w) (Place q L J)
  same : forall b a c d, axis b = axis a -> group (label c b) = group (label d a)
  separate : forall b a c d, axis b = axis a -> label c b = label d a ->
    b = a /\ off c = off d

def pack (a : Equiv (Prod Bool (Fin l)) (Fin L))
    (b : Equiv (Prod Bool (Fin j)) (Fin J)) :
    Equiv (Prod Bool (Place q l j)) (Place q L J) where
  toFun
    | (s,.inl (i,x)) => .inl (i,a (s,x))
    | (s,.inr y) => .inr (b (s,y))
  invFun
    | .inl (i,x) => ((a.symm x).1,.inl (i,(a.symm x).2))
    | .inr y => ((b.symm y).1,.inr (b.symm y).2)
  left_inv := by
    intro z
    cases z with | mk s z =>
    cases z <;> simp
  right_inv := by
    rintro (x|y) <;> simp

def rotate {m : Nat} (z : Fin m) : Equiv.Perm (Fin m) :=
  letI : NeZero m := NeZero.mk (by have := z.isLt; omega)
  Equiv.addRight z

theorem rotate_eq {m : Nat} (x a b : Fin m) (h : rotate a x = rotate b x) : a = b := by
  let : NeZero m := NeZero.mk (by have := x.isLt; omega)
  exact add_left_cancel (a:=x) (b:=a) (c:=b) h

def roll (q : Nat) (d : Nat) (a : d < l) (b : d < j) : Equiv.Perm (Place q l j) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (rotate (Fin.mk d a)))
    (rotate (Fin.mk d b))

theorem roll_eq (x : Place q l j) {d e : Nat} (a : d < l) (b : d < j)
    (u : e < l) (v : e < j) (h : roll q d a b x = roll q e u v x) : d = e := by
  cases x with
  | inl z =>
    have eq := congrArg Prod.snd (Sum.inl.inj h)
    exact congrArg Fin.val (rotate_eq z.2 (Fin.mk d a) (Fin.mk e u) eq)
  | inr z =>
    exact congrArg Fin.val (rotate_eq z (Fin.mk d b) (Fin.mk e v) (Sum.inr.inj h))

theorem pack_roll (a : Equiv (Prod Bool (Fin l)) (Fin L))
    (b : Equiv (Prod Bool (Fin j)) (Fin J)) (x : Place q l j) (s : Bool)
    {d : Nat} (h : d < l) (k : d < j) :
    group (pack a b (s,roll q d h k x)) = group x := by
  cases x <;> rfl

def shifts (off : C -> Nat) (lt : forall c, off c < j)
    (le : j <= l) (hl : 2*l = L) (hj : 2*j = J) (hw : q*l+j = w) :
    Shift q L J w off := by
  let a : Equiv (Prod Bool (Fin l)) (Fin L) := Fintype.equivOfCardEq (by simp [hl])
  let b : Equiv (Prod Bool (Fin j)) (Fin J) := Fintype.equivOfCardEq (by simp [hj])
  let e : Equiv (Fin w) (Place q l j) := Fintype.equivOfCardEq (by simp [Place, hw])
  let R (c : C) := roll q (off c) ((lt c).trans_le le) (lt c)
  let E (c : C) := (halves (Fin w)).symm.trans
    ((Equiv.prodCongr (Equiv.refl Bool) (e.trans (R c))).trans (pack a b))
  have form (c : C) (x : Slot w) :
      E c x = pack a b (((halves (Fin w)).symm x).1, R c (e (axis x))) := by
    cases x <;> rfl
  refine Shift.mk E ?_ ?_
  . intro x y c d h
    rw [form, form, h]
    exact (pack_roll _ _ _ _ _ _).trans (pack_roll _ _ _ _ _ _).symm
  . intro x y c d h eq
    rw [form, form, h] at eq
    have t := Prod.mk.inj ((pack a b).injective eq)
    refine And.intro ?_ (roll_eq (e (axis y)) _ _ _ _ t.2)
    apply (halves (Fin w)).symm.injective
    apply Prod.ext t.1
    cases x <;> cases y <;> exact h

namespace Shift
variable {off : C -> Nat} (r : Shift q L J w off)

def index : Equiv (Lane q L J C) (Prod (Slot w) C) where
  toFun p := ((r.label p.2).symm p.1,p.2)
  invFun p := (r.label p.2 p.1,p.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem label_index (i : Lane q L J C) : r.label (r.index i).2 (r.index i).1 = i.1 :=
  (r.label i.2).apply_symm_apply i.1

theorem support {X Y : Mat C} {a b : Slot w} {c d : C}
    (h : sparse (swap (Fin w)) X Y (a,c) (b,d) <> 0) :
    axis a = axis b /\ ((a = b /\ X c d <> 0) \/ (a <> b /\ Y c d <> 0)) := by
  cases a <;> cases b <;>
    simp [sparse, Matrix.one_apply, Second.swap, axis, ite_mul] at * <;> grind

theorem block {X Y : Mat C} {i j : Lane q L J C}
    (h : sparse (swap (Fin w)) X Y (r.index i) (r.index j) <> 0) :
    group i.1 = group j.1 := by
  have e := (support (a:=(r.index i).1) (b:=(r.index j).1)
    (c:=(r.index i).2) (d:=(r.index j).2) h).1
  simpa only [r.label_index] using r.same _ _ (r.index i).2 (r.index j).2 e

theorem unique {X Y : Mat C}
    (sx : forall {c d e}, X c d <> 0 -> X c e <> 0 -> off d = off e -> d = e)
    (sy : forall {c d e}, Y c d <> 0 -> Y c e <> 0 -> off d = off e -> d = e)
    (i : Lane q L J C) (a : Place q L J) (d e : C)
    (hd : sparse (swap (Fin w)) X Y (r.index i) (r.index (a,d)) <> 0)
    (he : sparse (swap (Fin w)) X Y (r.index i) (r.index (a,e)) <> 0) : d = e := by
  let u := (r.index i).1
  let b := (r.index (a,d)).1
  let z := (r.index (a,e)).1
  have h := support (a:=u) (b:=b) (c:=i.2) (d:=d) hd
  have g := support (a:=u) (b:=z) (c:=i.2) (d:=e) he
  have eq := r.separate b z d e (h.1.symm.trans g.1)
    ((r.label_index (a,d)).trans (r.label_index (a,e)).symm)
  rcases h.2 with hd' | hd' <;> rcases g.2 with he' | he'
  . exact sx hd'.2 he'.2 eq.2
  . exact (he'.1 (hd'.1.trans eq.1)).elim
  . exact (hd'.1 (he'.1.trans eq.1.symm)).elim
  . exact sy hd'.2 he'.2 eq.2

end Shift
end Young.Eight.Rows.Start
