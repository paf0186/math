import Eight.RowSets
import Eight.CycleMatrix
import Eight.CycleIsolate

/- Young 2612.10047, Section 7.2. -/
noncomputable section
namespace Young.Eight.Rows
open Finset
open scoped Classical

namespace Cycles

variable {n h k : Nat} [NeZero n]

def middle (n h : Nat) [NeZero n] : Finset (Point n) :=
  univ.filter fun p => 0 < p.1.val /\ p.1.val < h

theorem middle_card (order : n = 2*h+1) (big : 3 <= h) :
    (middle n h).card + 3 = n := by
  have e : (middle n h).card = ((Ioo 0 h).product (univ : Finset (Fin 2))).card := by
    apply card_bij (fun p _ => (p.1.val,p.2))
    . intro p hp
      simpa [middle] using hp
    . intro p _ q _ eq
      exact Prod.ext (ZMod.val_injective n (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
    . intro (x,c) hx
      have lt := (mem_Ioo.mp (mem_product.mp hx).1)
      refine Exists.intro ((x : ZMod n),c) (Exists.intro ?_ ?_)
      . simp only [middle, mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt (show x < n by omega)]
        exact lt
      . simp [ZMod.val_natCast_of_lt (show x < n by omega)]
  have prod := card_product (Ioo 0 h) (univ : Finset (Fin 2))
  rw [card_univ, Fintype.card_fin, Nat.card_Ioo] at prod
  rw [e, show ((Ioo 0 h).product (univ : Finset (Fin 2))).card = _ from prod]
  omega

theorem val_eq (x y : ZMod n) : x = y <-> x.val = y.val :=
  (ZMod.val_injective n).eq_iff.symm

theorem fresh_points (order : n = 2*h+1) (big : 3 <= h) (v : ZMod n)
    (hv : v.val = 2*h \/ v.val = 0) :
    Fresh (middle n h) [(0,0),((h+1 : Nat),0),(h,0),
      ((2*h : Nat),0),(h,1),(v,1)] := by
  have hh := ZMod.val_natCast_of_lt (show h < n by omega)
  have hs := ZMod.val_natCast_of_lt (show h+1 < n by omega)
  have hd := ZMod.val_natCast_of_lt (show 2*h < n by omega)
  constructor
  . simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      Prod.mk.injEq, val_eq, ZMod.val_zero, hh, hs, hd]
    simp
    omega
  . intro p hp
    simp only [List.mem_cons, List.not_mem_nil] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | f
    all_goals simp only [middle, mem_filter, mem_univ, ZMod.val_zero, hh, hs, hd]
    all_goals first | contradiction | (simp only [true_and]; omega)

theorem pos_row [NeZero h] (order : n = 2*h+1) (i : Place n k) (hi : label i = (0,0)) :
    pat h (Sum.inl i) = (fun p => Membership.mem
      (insert (0,0) (insert ((h : ZMod n),0) (insert ((h : ZMod n),1) (middle n h)))) p) := by
  funext p
  apply propext
  have zero : i.1 = 0 := congrArg (fun t : Point n => t.1) hi
  simp only [pat, hi, window, zero, middle, mem_filter, mem_univ, mem_insert, Prod.ext_iff,
    val_eq, ZMod.val_zero, ZMod.val_natCast_of_lt (show h < n by omega), true_and, Fin.ext_iff]
  have hp := NeZero.pos h
  have hc := p.2.isLt
  simp only [Fin.val_zero, Fin.val_one]
  omega

theorem neg_row [NeZero h] (order : n = 2*h+1) (j : Place n k) (hj : label j = ((h : ZMod n),0)) :
    pat h (Sum.inr j) = (fun p => Membership.mem
      (insert (0,0) (insert ((h : ZMod n),0) (insert (0,1) (middle n h)))) p) := by
  funext p
  apply propext
  have top : j.1 = (h : ZMod n) := congrArg (fun t : Point n => t.1) hj
  have lt := ZMod.val_lt p.1
  simp only [pat, hj, window, top, middle, mem_filter, mem_univ, mem_insert, Prod.ext_iff,
    val_eq, ZMod.val_zero, ZMod.val_natCast_of_lt (show h < n by omega), true_and, Fin.ext_iff]
  have hp := NeZero.pos h
  have hc := p.2.isLt
  simp only [Fin.val_zero, Fin.val_one]
  omega

namespace Data
variable [NeZero h] (D : Data n h k)

def move (j : Index n k) (r : Point n) : Move (Index n k) (Point n) :=
  Move.mk (fun i => Ne (D.W i j) 0) (D.frame.lab j) r

theorem pos_safe (i : Place n k) (hi : label i = (0,0)) :
    D.frame.Safe (D.move (.inl i) (((h+1 : Nat) : ZMod n),0)) := by
  have order := D.order
  have zero : i.1 = 0 := congrArg (fun t : Point n => t.1) hi
  have hs := ZMod.val_natCast_of_lt (show h+1 < n by have := NeZero.pos h; omega)
  refine Exists.intro (.inl i) (And.intro rfl (And.intro (fun _ => Iff.rfl) ?_))
  intro t hit
  change Not (pat h t (((h+1 : Nat) : ZMod n),0))
  cases t with
  | inl j =>
    cases D.pp.mp hit
    simp only [pat, hi, zero, window, Prod.mk.injEq, val_eq, hs, ZMod.val_zero]
    omega
  | inr j =>
    have w := D.support (i:=i) (j:=j) hit
    simp only [window,zero,ZMod.val_zero] at w
    simp only [pat, label, window, Prod.mk.injEq, val_eq, hs]
    omega

theorem neg_safe (j : Place n k) (c : Fin 2) (hj : label j = ((h : ZMod n),c)) :
    D.frame.Safe (D.move (.inr j) (((2*h : Nat) : ZMod n),c)) := by
  have order := D.order
  have top : j.1 = (h : ZMod n) := congrArg (fun t : Point n => t.1) hj
  have hh := ZMod.val_natCast_of_lt (show h < n by omega)
  have hd := ZMod.val_natCast_of_lt (show 2*h < n by omega)
  have hp := NeZero.pos h
  refine Exists.intro (.inr j) (And.intro rfl (And.intro (fun _ => Iff.rfl) ?_))
  intro t hit
  change Not (pat h t (((2*h : Nat) : ZMod n),c))
  cases t with
  | inl i =>
    have w := D.support (i:=i) (j:=j) hit
    have lt := ZMod.val_lt i.1
    simp only [window,top,hh] at w
    simp only [pat, label, window, Prod.mk.injEq, val_eq, hd]
    omega
  | inr i =>
    cases D.nn.mp hit
    simp only [pat, hj, window, Prod.mk.injEq, val_eq, top, hh, hd]
    omega

theorem witness (big : 3 <= h) : Nonempty (Witness D.frame) := by
  let i : Place n k := (0,0,0)
  have order := D.order
  have hi : label i = (0,0) := rfl
  have w : window h i.1 (h : ZMod n) := by
    simp [window, i, ZMod.val_natCast_of_lt (show h < n by omega)]
    omega
  cases (D.right i ((h : ZMod n),0) w).exists with | intro j hj =>
  cases (D.right i ((h : ZMod n),1) w).exists with | intro l hl =>
  refine Nonempty.intro {
    A := D.move (.inl i) (((h+1 : Nat) : ZMod n),0)
    B := D.move (.inr j) (((2*h : Nat) : ZMod n),0)
    C := D.move (.inr l) (((2*h : Nat) : ZMod n),1)
    V := middle n h
    d := (0,1)
    i := .inl i
    j := .inr j
    size := middle_card order big
    fresh := ?fresh
    other := ?other
    sa := D.pos_safe i hi
    sb := D.neg_safe j 0 hj.1
    sc := D.neg_safe l 1 hl.1
    pair := ?pair
    yes := hl.2
    no := ?miss
    first := ?first
    second := ?second }
  case fresh =>
    simp only [move, frame, Sum.elim_inl, Sum.elim_inr, hi, hj.1, hl.1]
    exact fresh_points order big _ (Or.inl (ZMod.val_natCast_of_lt (by omega)))
  case other =>
    simp only [move, frame, Sum.elim_inl, Sum.elim_inr, hi, hj.1, hl.1]
    exact fresh_points order big _ (Or.inr ZMod.val_zero)
  case pair =>
    intro t
    change Ne (D.W t (.inl i)) 0 /\ Ne (D.W t (.inr j)) 0 <-> _
    cases t with
    | inl a =>
      rw [D.pp]
      simp only [Sum.inl.injEq, reduceCtorEq, or_false]
      apply and_iff_left_of_imp
      intro eq
      subst a
      exact hj.2
    | inr a =>
      rw [D.nn]
      simp only [Sum.inr.injEq, reduceCtorEq, false_or]
      apply and_iff_right_of_imp
      intro eq
      subst a
      exact hj.2
  case miss =>
    intro hit
    have eq := D.nn.mp hit
    have e := hj.1.symm.trans ((congrArg label eq).trans hl.1)
    simp at e
  case first =>
    rw [point_eq]
    change atom (pat h (.inl i)) = _
    rw [pos_row order i hi]
    simp only [move, frame, Sum.elim_inl, Sum.elim_inr, hi, hj.1, hl.1]
  case second =>
    rw [point_eq]
    change atom (pat h (.inr j)) = _
    rw [neg_row order j hj.1]
    simp only [move, frame, Sum.elim_inl, Sum.elim_inr, hi, hj.1]

end Data
end Cycles

open Cycles in
theorem cycle : Cycle := by
  intro n k x _ packets odd large bound X _ _ card
  cases odd with | intro h order =>
  have big : 3 <= h := by omega
  let : NeZero n := NeZero.mk (by omega)
  cases packets h (by omega) (by omega) with | intro v p =>
  cases p with | intro pos p =>
  have eq : k = v := Nat.succ.inj p.1
  subst v
  cases p.2 with | intro cert col =>
  let D : Data n h k := Data.mk order cert col
  cases D.witness big with | intro w =>
  refine w.realize ?cost ?labels
  case cost =>
    simp [Index, Place, Tap, ZMod.card, B, pow_succ]
    ring
  case labels =>
    simp [Point, ZMod.card, card, mul_comm]

end Young.Eight.Rows
