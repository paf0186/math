module

public import Levels.Exception

/-! An exhaustive check of short and long row sums. Only four integers
are passed from one row to the next. Repetition of a row type is allowed. -/
@[expose] public section
namespace NearMiss.Levels.Twenty
open Finset

structure Stat where
  cost : Int
  short : Int
  long : Int
  cross : Int
  deriving DecidableEq

def stat (k u v : Int) : Stat := Stat.mk k (u*u) (v*v) (u*v)

def total (f : Fin 20 -> Stat) (S : Finset (Fin 20)) : Stat :=
  Stat.mk (S.sum fun i => (f i).cost) (S.sum fun i => (f i).short)
    (S.sum fun i => (f i).long) (S.sum fun i => (f i).cross)

def plus (x y : Stat) : Stat := Stat.mk (x.cost+y.cost) (x.short+y.short)
  (x.long+y.long) (x.cross+y.cross)
def minus (x y : Stat) : Stat := Stat.mk (x.cost-y.cost) (x.short-y.short)
  (x.long-y.long) (x.cross-y.cross)

def suffix (p : Stat -> List Stat -> Bool) : List Stat -> Bool
  | [] => false
  | x::xs => p x (x::xs) || suffix p xs

/-- It suffices to try multisets. Choose a row of the earliest type
present, then keep this type and the part of the list after it. -/
theorem suffix_pick {S : Finset (Fin 20)} (hs : S.Nonempty) (f : Fin 20 -> Stat)
    (p : Stat -> List Stat -> Bool) (xs : List Stat)
    (hm : forall i, Membership.mem S i -> Membership.mem xs (f i))
    (hp : forall i, Membership.mem S i -> forall ys,
      (forall j, Membership.mem S j -> Membership.mem ys (f j)) -> p (f i) ys = true) :
    suffix p xs = true := by
  induction xs with
  | nil =>
    cases hs with | intro i hi => exact False.elim (List.not_mem_nil (hm i hi))
  | cons x xs ih =>
    rw [suffix,Bool.or_eq_true]
    by_cases e : Exists fun i => And (Membership.mem S i) (f i = x)
    . cases e
      rename_i i hi
      left
      have h := hp i hi.1 _ hm
      rwa [hi.2] at h
    right
    apply ih
    intro j hj
    exact (List.mem_cons.mp (hm j hj)).resolve_left (fun h => e (Exists.intro j (And.intro hj h)))

def chooseRows (base reserve : Int) (next : Stat -> Bool) : Nat -> List Stat -> Stat -> Bool
  | 0, _, z => next z
  | n+1, xs, z =>
    suffix (fun x ys => decide (x.cost + (n:Int)*base + reserve <= z.cost) &&
      chooseRows base reserve next n ys (minus z x)) xs

theorem chooseRows_ok (f : Fin 20 -> Stat) (next : Stat -> Bool) (w : Stat)
    (hw : next w = true) {n : Nat} {S : Finset (Fin 20)}
    (hc : S.card = n) (xs : List Stat)
    (hm : forall i, Membership.mem S i -> Membership.mem xs (f i))
    {base : Int} (lo : forall i, Membership.mem S i -> base <= (f i).cost) {r : Int} (hr : r <= w.cost) :
    chooseRows base r next n xs (plus (total f S) w) = true := by
  induction n generalizing S xs with
  | zero =>
    rw [card_eq_zero.mp hc,chooseRows]
    simpa [plus,total] using hw
  | succ n ih =>
    rw [chooseRows]
    apply suffix_pick (card_pos.mp (by omega)) f _ _ hm
    intro i hi ys hy
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    . have h : (S.erase i).sum (fun _ => base) <= (S.erase i).sum (fun j => (f j).cost) :=
        sum_le_sum fun j hj => lo j (mem_of_mem_erase hj)
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,hc,Nat.add_sub_cancel,
        sum_erase_eq_sub hi] at h
      change (f i).cost + (n:Int)*base + r <= (S.sum fun j => (f j).cost) + w.cost
      omega
    have eq : minus (plus (total f S) w) (f i) = plus (total f (S.erase i)) w := by
      simp only [minus,plus,total,sum_erase_eq_sub hi,Stat.mk.injEq]
      omega
    rw [eq]
    exact ih (by rw [card_erase_of_mem hi,hc]; omega) ys
      (fun j hj => hy j (mem_of_mem_erase hj)) (fun j hj => lo j (mem_of_mem_erase hj))

end NearMiss.Levels.Twenty
