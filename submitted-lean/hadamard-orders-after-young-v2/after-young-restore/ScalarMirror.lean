module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Card

/-! Reflected lags in 2612.09452, Appendix A, item G.
The two lags partition the left and right endpoints into two copies
of the word. See wall-4m.md, Section 3.1. -/

@[expose] public section

namespace Young.Mirror

open Finset

variable {r a b c s : Nat}

/-- True encodes a minus sign. No lag wraps around. -/
def bit (w : Fin a -> Bool) (i : Nat) : Int :=
  if h : i < a then if w (Fin.mk i h) then 1 else 0 else 0

def word (w : Fin a -> Bool) (d : Nat) : Int :=
  (range (a - d)).sum fun i => (1 - 2 * bit w i) * (1 - 2 * bit w (d + i))

def corr (W : Fin r -> Fin a -> Bool) (d : Nat) : Int :=
  univ.sum fun j => word (W j) d

private def pairs (w : Fin a -> Bool) (d : Nat) : Int :=
  (range (a - d)).sum fun i => bit w i * bit w (d + i)

private lemma expand (w : Fin a -> Bool) (d : Nat) :
    word w d = ((a - d : Nat) : Int) -
      2 * ((range (a - d)).sum (bit w) + (range (a - d)).sum (fun i => bit w (d + i))) +
      4 * pairs w d := by
  have product (x y : Int) : (1 - 2 * x) * (1 - 2 * y) =
      1 - 2 * (x + y) + 4 * (x * y) := by ring
  simp only [word, pairs, product, sum_add_distrib, sum_sub_distrib, <- mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  ring

private lemma reflect (w : Fin a -> Bool) (d : Nat) (hd : d <= a) :
    word w d + word w (a - d) =
      (a : Int) + 4 * (pairs w d + pairs w (a - d) - (range a).sum (bit w)) := by
  have left := sum_range_add (bit w) d (a - d)
  have right := sum_range_add (bit w) (a - d) d
  rw [Nat.add_sub_of_le hd] at left
  rw [Nat.sub_add_cancel hd] at right
  rw [expand, expand, Nat.sub_sub_self hd, Int.natCast_sub hd]
  linarith

/-- The summed correlation at reflected lags is the total length modulo four. -/
theorem obstruction (W : Fin r -> Fin a -> Bool) (hb : 0 < b)
    (hba : 2 * b <= a) (has : a <= 2 * s)
    (zero : forall d, b <= d -> d <= s -> corr W d = 0) :
    Dvd.dvd 4 (r * a) := by
  let d := a / 2
  have h := sum_congr (Eq.refl (univ : Finset (Fin r)))
    (fun j _ => reflect (W j) d (by omega))
  rw [sum_add_distrib, sum_add_distrib, <- mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have hl := zero d (by omega) (by omega)
  have hr := zero (a - d) (by omega) (by omega)
  unfold corr at hl hr
  rw [hl, hr] at h
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_mul]
  refine Exists.intro (-(univ.sum fun j => pairs (W j) d + pairs (W j) (a - d) -
    (range a).sum (bit (W j)))) ?_
  change (r : Int) * a = 4 * _
  linarith

lemma corr_zero (W : Fin r -> Fin a -> Bool) {d : Nat} (hd : a <= d) :
    corr W d = 0 := by
  simp [corr, word, Nat.sub_eq_zero_of_le hd]

/-- Combined aperiodic correlations of the three families. -/
def combined (A : Fin r -> Fin a -> Bool) (B : Fin r -> Fin b -> Bool)
    (C : Fin r -> Fin c -> Bool) (d : Nat) : Int :=
  corr A d + corr B d + corr C d

theorem fold_obstruction (A : Fin r -> Fin a -> Bool) (B : Fin r -> Fin b -> Bool)
    (C : Fin r -> Fin c -> Bool) (hcb : c <= b) (hba : 2 * b <= a)
    (hac : a <= 2 * (b + c))
    (zero : forall d, 0 < d -> d < a + b + c ->
      combined A B C d + combined A B C (a + b + c - d) = 0) :
    Dvd.dvd 4 (r * a) := by
  by_cases hb : b = 0
  . simp [show a = 0 by omega]
  apply obstruction A (by omega : 0 < b) hba hac
  intro d hd hu
  have h := zero d (by omega) (by omega)
  set e := a + b + c - d
  simpa only [combined, corr_zero B hd, corr_zero C (hcb.trans hd),
    corr_zero A (show a <= e by omega), corr_zero B (show b <= e by omega),
    corr_zero C (show c <= e by omega), add_zero] using h

end Young.Mirror
