module

public import Levels.HallCensus.Orbit
public import Levels.Hall
public import Levels.Completion.Small.Support.Bits
import Mathlib.Tactic

/-! From the two-element balanced fields of a Hall form to the
twelve off-diagonal orientation bits. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Orientations
open _root_.Levels _root_.Levels.Hall Finset Completion.Pattern

abbrev L := Large 2
abbrev A := _root_.Levels.Hall.Small

structure Order (f : L -> A) where
  first : A -> L
  second : A -> L
  diff : forall a, Ne (first a) (second a)
  pair : forall a, _root_.Levels.Hall.field f a = {first a,second a}

variable {f g : L -> A}

theorem order_exists (h : Balanced f) : Nonempty (Order f) := by
  choose i j hij using fun a => card_eq_two.mp (h a)
  exact Nonempty.intro (Order.mk i j (fun a => (hij a).1) (fun a => (hij a).2))

def which (i : I) : A := Fin.mk (group i) (by unfold group; split <;> omega)

def Order.line (r : Order f) (a : A) (d : Bool) := if d then r.second a else r.first a

theorem Order.label (r : Order f) (a : A) (d : Bool) : f (r.line a d) = a := by
  have h : Membership.mem (_root_.Levels.Hall.field f a) (r.line a d) := by
    cases d <;> simp [r.pair,line]
  exact (mem_filter.mp h).2

def Order.atIndex (r : Order f) (i : I) : Index 2 :=
  if i.val < 4 then Sum.inl (which i) else Sum.inr (r.line (which i) (decide (i.val % 2 = 1)))

theorem Order.injective (r : Order f) : Function.Injective r.atIndex := by
  intro i j e
  unfold atIndex at e
  split_ifs at e with a b b
  . have eq := congrArg Fin.val (Sum.inl.inj e)
    apply Fin.ext
    simpa [which,group,a,b] using eq
  have u := Sum.inr.inj e
  have eq : which i = which j := by simpa only [label] using congrArg f u
  have same : i.val % 2 = j.val % 2 := by
    rw [eq] at u
    have ne := r.diff (which j)
    unfold line at u
    split_ifs at u <;> simp only [decide_eq_true_eq] at * <;> first | omega | exact False.elim (ne u) | exact False.elim (ne u.symm)
  have h := congrArg Fin.val eq
  simp [which,group,a,b] at h
  exact Fin.ext (by omega)

noncomputable def Order.labels (r : Order f) : Equiv I (Index 2) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    (And.intro r.injective (by simp [Index,Large,_root_.Levels.Hall.Small])))

def position (a b : A) := 3*a.val + (if b.val < a.val then b.val else b.val-1)

def left (k : Nat) := Fin.ofNat 4 (k/3)
def right (k : Nat) := Fin.ofNat 4 (if k%3 < k/3 then k%3 else k%3+1)

theorem positions : forall a b : A, Ne a b -> And (position a b < 12)
    (And (left (position a b) = a) (right (position a b) = b)) := by decide +kernel

def bit (D : LargeSquare 2) (r : Order f) (c : Order g) (k : Nat) : Bool :=
  decide (D (r.first (left k)) (c.second (right k)) = -1)

def pattern (D : LargeSquare 2) (r : Order f) (c : Order g) :=
  point (bit D r c) 12

theorem orientation (D : LargeSquare 2) (r : Order f) (c : Order g)
    (a b : A) (ne : Ne a b) : (pattern D r c).testBit (position a b) =
      decide (D (r.first a) (c.second b) = -1) := by
  have h := positions a b ne
  unfold pattern
  rw [Completion.Small.Prefix.point_bit _ h.1]
  simp only [bit,h.2.1,h.2.2]

theorem field_entry (r : Order f) (c : Order g) {D : LargeSquare 2}
    (hd : _root_.Levels.Hall.Signs D) (hs : FieldSums f g D)
    (a b : A) (x y : Bool) :
    D (r.line a x) (c.line b y) = if a = b then 1
      else if (pattern D r c).testBit (position a b) = (x != y) then -1 else 1 := by
  have row (i) := hs.1 (r.line a i) b
  have col (i) := hs.2 (c.line b i) a
  simp only [c.pair,r.pair,sum_pair (c.diff b),sum_pair (r.diff a),Order.label] at row col
  have h1 := row false
  have h2 := row true
  have h3 := col false
  have h4 := col true
  have a1 := hd (r.first a) (c.first b)
  have a2 := hd (r.first a) (c.second b)
  have a3 := hd (r.second a) (c.first b)
  have a4 := hd (r.second a) (c.second b)
  simp only [Order.line,Bool.false_eq_true,ite_true,ite_false] at h1 h2 h3 h4
  by_cases e : a = b
  . cases x <;> cases y <;> simp only [Order.line,Bool.false_eq_true,ite_true,ite_false,
      e] at * <;> omega
  rw [ite_eq_right e,orientation D r c a b e]
  cases x <;> cases y <;> simp [Order.line,e,Ne.symm e] at * <;> split <;> omega

theorem field_form (r : Order f) (c : Order g) {D : LargeSquare 2}
    (hd : _root_.Levels.Hall.Signs D) (hs : FieldSums f g D) :
    (positive f g D).submatrix r.labels c.labels = form (pattern D r c) := by
  ext i j
  change positive f g D (r.atIndex i) (c.atIndex j) = sign _ i j
  have eq : Iff (which i = which j) (group i = group j) := Fin.ext_iff
  by_cases a : i.val < 4 <;> by_cases b : j.val < 4 <;>
    simp only [positive,block,Order.atIndex,Matrix.of_apply,sign,a,b,ite_true,ite_false,
      decide_true,decide_false,Bool.true_or,Bool.false_or,Bool.false_eq_true,
      Order.label,P,eq]
  . simp only [show Iff (which j = which i) (group i = group j) from Eq.comm.trans eq]
  rw [field_entry r c hd hs]
  have e : (decide (i.val % 2 = 1) != decide (j.val % 2 = 1)) =
      (i.val % 2 != j.val % 2) := by
    have t : forall u v : I, (decide (u.val % 2 = 1) != decide (v.val % 2 = 1)) =
        (u.val % 2 != v.val % 2) := by decide +kernel
    exact t i j
  simp only [eq,e]
  rfl

end NearMiss.Levels.HallCensus.Orientations
