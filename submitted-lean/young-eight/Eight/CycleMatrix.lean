import Eight.CyclePacket
import Eight.CycleMoves

/- Young 2612.10047, Section 7.2. -/
noncomputable section
namespace Young.Eight.Rows.Cycles
open Finset Matrix OddPart ButsonTowers.ShortIntervalPacket
open scoped Classical

abbrev Point (n : Nat) := Prod (ZMod n) (Fin 2)
abbrev Tap (k : Nat) := Prod (Fin (2^k)) (Fin 2)
abbrev Place (n k : Nat) := Prod (ZMod n) (Tap k)
abbrev Index (n k : Nat) := Sum (Place n k) (Place n k)

variable {n h k : Nat} [NeZero n] [NeZero h]

def window (h : Nat) (x y : ZMod n) : Prop :=
  (x.val < y.val /\ y.val <= x.val+h) \/ y.val+h < x.val

theorem window_iff (order : n = 2*h+1) (x y : ZMod n) :
    window h x y <-> Exists fun t : ZMod h => y = x + 1 + t.val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have val (t : ZMod h) : (x+1+t.val).val = (x.val+1+t.val) % n := by
    rw [add_assoc, add_comm (1 : ZMod n), <- Nat.cast_succ,
      ZMod.val_add, ZMod.val_natCast_of_lt (by have := ZMod.val_lt t; omega),
      Nat.add_right_comm, Nat.add_assoc]
  unfold window
  constructor
  . intro hw
    let a := if x.val < y.val then y.val-x.val-1 else y.val+n-x.val-1
    have ha : a < h := by unfold a; split <;> omega
    refine Exists.intro (a : ZMod h) (ZMod.val_injective n ?_)
    rw [val, ZMod.val_natCast_of_lt ha]
    unfold a
    split
    . rw [Nat.mod_eq_of_lt (by omega)]; omega
    . rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  . rintro he
    cases he with | intro t ht =>
    have eq := congrArg ZMod.val ht
    rw [val] at eq
    have := ZMod.val_lt t
    by_cases lo : x.val+1+t.val < n
    . rw [Nat.mod_eq_of_lt lo] at eq; omega
    . rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq; omega

def label (i : Place n k) : Point n := (i.1,i.2.2)

def pat (h : Nat) : Index n k -> Point n -> Prop
  | .inl i, p => label i = p \/ window h i.1 p.1
  | .inr i, p => label i = p \/ window h p.1 i.1

def colourFlip (i : Place n k) : Place n k := (i.1,i.2.1,Equiv.swap 0 1 i.2.2)

omit [NeZero h] in
theorem balanced (order : n = 2*h+1) : defect (pat (k:=k) (n:=n) h) = 0 := by
  let e : Equiv.Perm (Place n k) := Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1))
  have comp (i : Place n k) : pat h (Sum.inr (e i)) =
      (fun p => Not (pat h (Sum.inl i) p)) := by
    funext p
    apply propext
    have hx := ZMod.val_lt i.1
    have hy := ZMod.val_lt p.1
    have eq : i.1 = p.1 <-> i.1.val = p.1.val := (ZMod.val_injective n).eq_iff.symm
    have flip : Equiv.swap (0 : Fin 2) 1 i.2.2 = p.2 <-> Ne i.2.2 p.2 := by
      generalize i.2.2 = a
      generalize p.2 = b
      decide +revert
    change (label (colourFlip i) = p \/ window h p.1 i.1) <-> _
    simp only [pat, label, colourFlip, Prod.ext_iff, eq, flip, window]
    omega
  rw [defect_atoms, Fintype.sum_sum_type]
  rw [<- Equiv.sum_comp e (fun i => atom (pat h (Sum.inr i)))]
  simp only [comp, atom_neg, sum_neg_distrib, add_neg_cancel]

structure Data (n h k : Nat) [NeZero n] [NeZero h] where
  order : n = 2*h+1
  cert : Certificate h k
  col : forall t, twoColours (cert.taps t)^T

namespace Data
variable (D : Data n h k)

def Q : Matrix (Place n k) (Place n k) Real :=
  (shifted D.cert.taps (1 : ZMod n)).map fun z => (z : Real)

theorem gram : D.Q * D.Q^T = (2*(h:Real)) .* (1 : Matrix (Place n k) _ Real) := by
  apply Matrix.ext
  intro i j
  have e := congrArg (fun M : Matrix (Place n k) _ Rat => (M i j : Real))
    (shifted_gram D.cert.taps (1 : ZMod n) D.cert.energy D.cert.lags)
  simpa [Q, Matrix.mul_apply, Matrix.one_apply, apply_ite] using e

include D in
theorem le : h <= n := by have := D.order; omega

theorem atTap {x y : ZMod n} {t : ZMod h} (eq : y = x+1+t.val) (i j : Tap k) :
    D.Q (x,i) (y,j) = (D.cert.taps t j i : Real) := by
  subst y
  rw [Q, Matrix.map_apply, shifted_at _ _ D.le]

theorem support {i j : Place n k} (nz : Ne (D.Q i j) 0) : window h i.1 j.1 := by
  apply (window_iff D.order _ _).mpr
  have v : Ne (shifted D.cert.taps (1 : ZMod n) i j) 0 := by
    intro z; apply nz; simp [Q,z]
  cases (shifted_ne_iff _ _ D.le i.1 i.2 j.1 j.2).mp v with
  | intro t ht => exact Exists.intro t ht.1

theorem sign (i j : Place n k) : D.Q i j = 0 \/ D.Q i j = 1 \/ D.Q i j = -1 := by
  by_cases z : D.Q i j = 0
  . exact Or.inl z
  cases (window_iff D.order _ _).mp (D.support z) with | intro t ht =>
  have e : D.Q i j = (D.cert.taps t j.2 (i.2.1,i.2.2) : Real) := D.atTap ht i.2 j.2
  cases D.cert.colours t j.2 i.2.2 with | intro a ha =>
  by_cases eq : i.2.1 = a
  . rcases ha.1 with sg | sg <;> rw [eq, sg] at e <;> simp [e]
  . rw [ha.2 _ eq] at e
    simp [e]

theorem right (i : Place n k) (p : Point n) (w : window h i.1 p.1) :
    ExistsUnique fun j => label j = p /\ Ne (D.Q i j) 0 := by
  cases (window_iff D.order _ _).mp w with | intro t ht =>
  cases D.col t i.2 p.2 with | intro a ha =>
  refine Exists.intro (p.1,a,p.2) (And.intro (And.intro rfl ?nz) ?uniq)
  case nz =>
    rw [D.atTap ht i.2 (a,p.2)]
    rcases ha.1 with z | z <;> simp [Matrix.transpose_apply] at z <;> simp [z]
  case uniq =>
    intro j hj
    have e := hj.1
    subst p
    have eq : j.2.1 = a := by
      by_contra ne
      apply hj.2
      refine (D.atTap ht i.2 j.2).trans ?_
      have z : D.cert.taps t j.2 i.2 = 0 := ha.2 _ ne
      simp [z]
    exact Prod.ext rfl (Prod.ext eq rfl)

theorem left (j : Place n k) (p : Point n) (w : window h p.1 j.1) :
    ExistsUnique fun i => label i = p /\ Ne (D.Q i j) 0 := by
  cases (window_iff D.order _ _).mp w with | intro t ht =>
  cases D.cert.colours t j.2 p.2 with | intro a ha =>
  refine Exists.intro (p.1,a,p.2) (And.intro (And.intro rfl ?nz) ?uniq)
  case nz =>
    rw [D.atTap ht (a,p.2) j.2]
    rcases ha.1 with z | z <;> simp [z]
  case uniq =>
    intro i hi
    have e := hi.1
    subst p
    have eq : i.2.1 = a := by
      by_contra ne
      apply hi.2
      refine (D.atTap ht i.2 j.2).trans ?_
      have z : D.cert.taps t j.2 i.2 = 0 := ha.2 _ ne
      simp [z]
    exact Prod.ext rfl (Prod.ext eq rfl)

def W : Matrix (Index n k) (Index n k) Real := fromBlocks 1 D.Q D.Q^T (-1)

theorem square : D.W * D.W^T = (n:Real) .* (1 : Matrix (Index n k) _ Real) := by
  have nz : Ne (2*(h:Real)) 0 := by have := NeZero.pos h; positivity
  have col := columnGram nz D.gram
  have hn : (n:Real) = 2*h+1 := by exact_mod_cast D.order
  unfold W
  rw [fromBlocks_transpose, fromBlocks_multiply, <- fromBlocks_one, hn, fromBlocks_smul]
  simp [D.gram, col, add_smul, add_comm (1 : Matrix (Place n k) _ Real)]

theorem signs (i j : Index n k) : D.W i j = 0 \/ D.W i j = 1 \/ D.W i j = -1 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => by_cases e : i = j <;> simp [W,e]
    | inr j => exact D.sign i j
  | inr i =>
    cases j with
    | inl j => exact D.sign j i
    | inr j => by_cases e : i = j <;> simp [W,e]

theorem pp {i j : Place n k} :
    Ne (D.W (.inl i) (.inl j)) 0 <-> i = j := by simp [W, Matrix.one_apply]

theorem nn {i j : Place n k} :
    Ne (D.W (.inr i) (.inr j)) 0 <-> i = j := by simp [W, Matrix.one_apply]

theorem apart {i j : Place n k} (nz : Ne (D.Q i j) 0) : Ne (label i) (label j) := by
  intro eq
  have e : i.1 = j.1 := congrArg (fun x : Point n => x.1) eq
  have w := D.support nz
  rw [e] at w
  simp [window] at w

theorem unique : forall i j l, Ne (D.W i j) 0 -> Ne (D.W i l) 0 ->
    Sum.elim label label j = Sum.elim label label l -> j = l := by
  rintro (i|i) (j|j) (l|l) hj hl eq
  . exact congrArg Sum.inl ((D.pp.mp hj).symm.trans (D.pp.mp hl))
  . cases D.pp.mp hj; exact (D.apart hl eq).elim
  . cases D.pp.mp hl; exact (D.apart hj eq.symm).elim
  . exact congrArg Sum.inr ((D.right i (label j) (D.support hj)).unique
      (And.intro rfl hj) (And.intro eq.symm hl))
  . exact congrArg Sum.inl ((D.left i (label j) (D.support hj)).unique
      (And.intro rfl hj) (And.intro eq.symm hl))
  . cases D.nn.mp hl; exact (D.apart hj eq).elim
  . cases D.nn.mp hj; exact (D.apart hl eq.symm).elim
  . exact congrArg Sum.inr ((D.nn.mp hj).symm.trans (D.nn.mp hl))

theorem sees (i : Index n k) (p : Point n) : pat h i p <->
    Exists fun j => Sum.elim label label j = p /\ Ne (D.W i j) 0 := by
  cases i with
  | inl i =>
    constructor
    . rintro (eq | w)
      . exact Exists.intro (Sum.inl i) (And.intro eq (D.pp.mpr rfl))
      . cases (D.right i p w).exists with | intro j hj =>
        exact Exists.intro (Sum.inr j) hj
    . intro hit
      cases hit with | intro j hj =>
      cases j with
      | inl j => cases D.pp.mp hj.2; exact Or.inl hj.1
      | inr j => rw [<- hj.1]; exact Or.inr (D.support hj.2)
  | inr i =>
    constructor
    . rintro (eq | w)
      . exact Exists.intro (Sum.inr i) (And.intro eq (D.nn.mpr rfl))
      . cases (D.left i p w).exists with | intro j hj =>
        exact Exists.intro (Sum.inl j) hj
    . intro hit
      cases hit with | intro j hj =>
      cases j with
      | inl j => rw [<- hj.1]; exact Or.inr (D.support hj.2)
      | inr j => cases D.nn.mp hj.2; exact Or.inl hj.1

def frame : Frame (Index n k) (Point n) n where
  W := D.W
  lab := Sum.elim label label
  p := pat h
  gram := D.square
  sign := D.signs
  unique := D.unique
  sees := D.sees
  bal := balanced D.order

end Data
end Young.Eight.Rows.Cycles
