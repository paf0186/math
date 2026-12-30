module

public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-! Truth tables of partial sign choices, stored one bit per choice. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Pattern

def point (s : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n+1 => point s n + if s n then 2^n else 0

theorem point_lt (s : Nat -> Bool) (n : Nat) : point s n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [point, pow_succ]
    split <;> omega

def cells (a b : Nat) : Nat -> Nat
  | 0 => 1
  | n+1 =>
    let t := cells a b n
    if a.testBit n then (if b.testBit n then t <<< (2^n) else t)
    else t ||| (t <<< (2^n))

theorem outside (a b n j : Nat) (h : 2^n <= j) : (cells a b n).testBit j = false := by
  induction n generalizing j with
  | zero =>
    rw [cells]
    exact Nat.testBit_lt_two_pow (by
      have : 1 <= j := h
      exact one_lt_pow (by decide) (by omega))
  | succ n ih =>
    rw [pow_succ] at h
    have low := ih j (by omega)
    have high := ih (j-2^n) (by omega)
    cases ha : a.testBit n <;> cases hb : b.testBit n <;>
      simp only [cells,ha,hb,Bool.false_eq_true,ite_false,ite_true,
        Nat.testBit_or,Nat.testBit_shiftLeft,low,high,Bool.and_false,Bool.or_self]

theorem inside (s : Nat -> Bool) (a b n : Nat)
    (h : (cells a b n).testBit (point s n) = true) :
    forall j, j < n -> a.testBit j = true -> s j = b.testBit j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have hl := point_lt s n
    have h1 := outside a b n (point s n + 2^n) (by omega)
    have h2 : Not (point s n >= 2^n) := by omega
    have h3 : point s n + 2^n >= 2^n := by omega
    have e : And ((cells a b n).testBit (point s n) = true)
        (a.testBit n = true -> s n = b.testBit n) := by
      cases ha : a.testBit n <;> cases hb : b.testBit n <;> cases hs : s n <;>
        simp [cells,point,ha,hb,hs,Nat.testBit_shiftLeft,h1,h2,h3] at h <;> simp [h]
    intro j hj hc
    by_cases he : j = n
    . subst j
      exact e.2 hc
    exact ih e.1 j (by omega) hc

def table {A : Type} (f : A -> Nat) : List A -> Nat
  | [] => 0
  | x::xs => f x ||| table f xs

theorem hit {A : Type} {f : A -> Nat} {xs : List A} {j : Nat}
    (h : (table f xs).testBit j = true) :
    Exists fun x => And (Membership.mem xs x) ((f x).testBit j = true) := by
  induction xs with
  | nil => simp [table] at h
  | cons x xs ih =>
    rw [table,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    . exact Exists.intro x (And.intro List.mem_cons_self h)
    cases ih h
    rename_i y hy
    exact Exists.intro y (And.intro (List.mem_cons_of_mem _ hy.1) hy.2)

theorem covers {A : Type} {f : A -> Nat} {xs : List A} {n : Nat}
    (h : table f xs = 2^(2^n)-1) (s : Nat -> Bool) :
    Exists fun x => And (Membership.mem xs x) ((f x).testBit (point s n) = true) := by
  apply hit
  rw [h,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (point_lt s n)

end NearMiss.Levels.Completion.Pattern
