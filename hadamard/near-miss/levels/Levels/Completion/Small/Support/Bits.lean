module

public import Levels.Completion.Small.Enumerate
import Mathlib.Tactic

/-! Truth tables for testing all next rows at once. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Prefix
open Pattern Finset

theorem point_bit (f : Nat -> Bool) {i n : Nat} (hi : i < n) :
    (point f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [point]
    by_cases h : i = n
    . subst i
      have a := Nat.testBit_lt_two_pow (point_lt f n)
      cases b : f n <;> simp [Nat.add_comm (point f n),Nat.testBit_two_pow_add_eq,a]
    have lt : i < n := by omega
    cases b : f n <;> simp [Nat.add_comm (point f n),Nat.testBit_two_pow_add_gt lt,ih lt]

def halves (n a b : Nat) := (a &&& (2^(2^n)-1)) ||| (b <<< (2^n))

theorem halves_bit (f : Nat -> Bool) (n a b : Nat) :
    (halves n a b).testBit (point f (n+1)) =
      (if f n then b else a).testBit (point f n) := by
  have h := point_lt f n
  have h' : Not (point f n + 2^n < 2^n) := by omega
  have g : point f n + 2^n >= 2^n := by omega
  have l : Not (point f n >= 2^n) := by omega
  cases e : f n <;> simp [halves,point,e,Nat.testBit_shiftLeft,h,h',g,l]

def weights : Nat -> Nat -> Nat
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => halves n (weights n k) (if k = 0 then 0 else weights n (k-1))

def wt (f : Nat -> Bool) (n : Nat) :=
  (range n).sum fun j => if f j then (1:Nat) else 0

theorem weight_bit (f : Nat -> Bool) (n : Nat) :
    (weights n (wt f n)).testBit (point f n) = true := by
  induction n with
  | zero => simp [weights,wt,point]
  | succ n ih =>
    have e : wt f (n+1) = wt f n + if f n then 1 else 0 := sum_range_succ _ _
    rw [weights,halves_bit,e]
    cases b : f n <;> simp [ih]

def odds (x : Nat) : Nat -> Nat
  | 0 => 0
  | n+1 =>
    let a := odds x n
    halves n a (if x.testBit n then (2^(2^n)-1) ^^^ a else a)

def overlap (f : Nat -> Bool) (x n : Nat) :=
  (range n).sum fun j => if f j && x.testBit j then (1:Nat) else 0

theorem odd_bit (f : Nat -> Bool) (x n : Nat) :
    (odds x n).testBit (point f n) = decide (overlap f x n % 2 = 1) := by
  induction n with
  | zero => simp [odds,overlap]
  | succ n ih =>
    have e : overlap f x (n+1) =
        overlap f x n + if f n && x.testBit n then 1 else 0 := sum_range_succ _ _
    rw [odds,halves_bit,e]
    have h := point_lt f n
    cases b : f n <;> cases c : x.testBit n <;> simp [ih,h]
    by_cases h0 : overlap f x n % 2 = 1
    . simp [h0,show Ne ((overlap f x n + 1) % 2) 1 by omega]
    simp [h0,show (overlap f x n + 1) % 2 = 1 by omega]

end NearMiss.Levels.Completion.Small.Prefix
