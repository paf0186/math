module

public import TwoPair.Labels

/-!
# Exact variation of a pair of periodic correlations

An oriented edge at shift d runs from x to x+d. The edge at -x-d reverses
both endpoints. We use the given orientation at 2x+d to select one of these
two edges. Fixed edges never change when a symmetric seed is changed.
-/

@[expose] public section

namespace TwoPair.Bin

open Finset
variable {G : Type} [AddCommGroup G]

abbrev zeroLabel : Label (0 : G → Bit) := ⟨rfl, fun _ => rfl⟩

/-- The sign on an edge of a single word. -/
def edge (p : G → Bit) (d x : G) := sgn (p x) * sgn (p (x+d))

def pairEdge (p s : G → Bit) (d x : G) := edge p d x + edge (p+s) d x

def toggle (u : G → Bit) (d x : G) := u x + u (x+d)

def mate (d x : G) := -(x+d)

def pick (c : G → Bit) (d x : G) := ival (c (x+(x+d)))

/-- Only within a single class of mask and pair product can an edge be active. -/
def active (a s p : G → Bit) (d x : G) :=
  if a x = a (x+d) ∧ s x = s (x+d) then edge p d x else 0

def weights (c a s p : G → Bit) (d x : G) := pick c d x * active a s p d x

theorem mate_mate (d x : G) : mate d (mate d x) = x := by simp [mate]

theorem mate_end (d x : G) : mate d x+d = -x := by simp [mate]

theorem toggle_mate {u : G → Bit} (hu : Label u) (d x : G) :
    toggle u d (mate d x) = toggle u d x := by
  rw [toggle, mate_end, mate, hu.symm, hu.symm, add_comm]
  rfl

theorem edge_add (p u : G → Bit) (d x : G) :
    edge (p+u) d x = edge p d x * sgn (toggle u d x) := by
  simp only [edge, toggle, Pi.add_apply, sgn_add, mul_mul_mul_comm (sgn (p x)) (sgn (u x))]

theorem edge_case (p s : G → Bit) (d x : G) :
    pairEdge p s d x = if s x = s (x+d) then 2 * edge p d x else 0 := by
  rw [pairEdge, edge_add, toggle]
  generalize s x = a
  generalize s (x+d) = b
  have h (a b : Bit) : sgn (a+b) = if a=b then 1 else -1 := by revert a b; decide
  rw [h]
  split <;> ring

theorem pair_change (p s u : G → Bit) (d x : G) :
    pairEdge p s d x - pairEdge (p+u) s d x =
      2 * pairEdge p s d x * ival (toggle u d x) := by
  unfold pairEdge
  rw [add_right_comm p u s, edge_add p u, edge_add (p+s) u]
  generalize toggle u d x = t
  unfold sgn
  ring

theorem mirror_edge {p a : G → Bit} (ha : p + rev p = a) (d x : G) :
    edge p d (mate d x) = edge p d x * sgn (toggle a d x) := by
  have he (y : G) : p (-y) = (p+a) y := by
    rw [← ha, ← add_assoc, add_twice, zero_add]
    rfl
  rw [← edge_add, edge, mate_end, mate, he, he, mul_comm]
  rfl

theorem mirrored_pair {p s a : G → Bit} (ha : p + rev p = a) (hs : Label s) (d x : G) :
    pairEdge p s d x + pairEdge p s d (mate d x) = 4 * active a s p d x := by
  rw [edge_case, edge_case, mate_end, mirror_edge ha]
  have h (b c : Bit) : sgn (b+c) = if b=c then 1 else -1 := by revert b c; decide
  rw [mate, hs.symm, hs.symm, toggle, h, active]
  by_cases hp : a x = a (x+d) <;> by_cases hq : s x = s (x+d) <;>
    simp [hp,hq, Ne.symm]
  ring

theorem pick_sum {c : G → Bit} (hc : Orientation c) (d x : G)
    (hne : x+(x+d) ≠ 0) : pick c d x + pick c d (mate d x) = 1 := by
  have h (a b : Bit) : a+b=1 → ival a + ival b = 1 := by revert a b; decide
  rw [pick, pick, mate_end, mate, show -(x+d)+ -x = -(x+(x+d)) by abel]
  exact h _ _ (hc.opposite _ hne)

theorem selected {c u : G → Bit} (hc : Orientation c) (hu : Label u) (d x : G) :
    (pick c d x + pick c d (mate d x)) * ival (toggle u d x) = ival (toggle u d x) := by
  by_cases h : x+(x+d) = 0
  · rw [toggle, eq_neg_of_add_eq_zero_right h, hu.symm, twice]
    simp [ival]
  rw [pick_sum hc d x h, one_mul]

variable [Fintype G]

def pairSum (p s : G → Bit) (d : G) := ∑ x, pairEdge p s d x
def cost (w : G → ℤ) (d : G) (u : G → Bit) := ∑ x, w x * ival (toggle u d x)

theorem mate_sum (f : G → ℤ) (d : G) : ∑ x, f (mate d x) = ∑ x, f x :=
  (show G ≃ G from ⟨mate d,mate d,mate_mate d,mate_mate d⟩).sum_comp f

theorem picked_sum {c u : G → Bit} (hc : Orientation c) (hu : Label u)
    (f : G → ℤ) (d : G) :
    (∑ x, f x * ival (toggle u d x)) =
    ∑ x, pick c d x * (f x+f (mate d x)) * ival (toggle u d x) := by
  have hs := mate_sum (fun x => pick c d (mate d x) * f x * ival (toggle u d x)) d
  simp only [mate_mate, toggle_mate hu] at hs
  simp only [mul_add, add_mul, sum_add_distrib, hs]
  rw [← sum_add_distrib]
  apply Fintype.sum_congr
  intro x
  conv_lhs => rw [← selected hc hu d x]
  ring

/-- The exact integer change produced by all symmetric flips in one pair. -/
theorem pair_variation {c a s p u : G → Bit} (hc : Orientation c) (ha : p + rev p = a)
    (hs : Label s) (hu : Label u) (d : G) :
    pairSum (p+u) s d = pairSum p s d - 8 * cost (weights c a s p d) d u := by
  have h : pairSum p s d - pairSum (p+u) s d =
      2 * (∑ x, pairEdge p s d x * ival (toggle u d x)) := by
    rw [pairSum, pairSum, ← sum_sub_distrib, mul_sum]
    exact Fintype.sum_congr _ _ fun x => by rw [pair_change, mul_assoc]
  rw [picked_sum hc hu (pairEdge p s d) d] at h
  have e : 2 * (∑ x, pick c d x * (pairEdge p s d x+pairEdge p s d (mate d x)) *
      ival (toggle u d x)) = 8 * cost (weights c a s p d) d u := by
    rw [cost, mul_sum, mul_sum]
    exact Fintype.sum_congr _ _ fun x => by rw [mirrored_pair ha hs, weights]; ring
  rw [e] at h
  omega

end TwoPair.Bin
