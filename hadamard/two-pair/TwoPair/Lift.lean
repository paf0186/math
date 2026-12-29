module

public import TwoPair.Edges

/-!
# Lifting sign choices

The integer equations split into a known value and a signed cut sum. Its
reduction modulo two gives the linear test for divisibility by 16. Its
polarization gives the quadratic test for divisibility by 32.
-/

@[expose] public section

namespace TwoPair.Bin

open Finset
variable {G : Type} [AddCommGroup G]

/-- A single choice of four labels and reflection orientation. -/
structure Family (G : Type) [AddCommGroup G] where
  c : G → Bit
  a : G → Bit
  b : G → Bit
  s : G → Bit
  t : G → Bit
  hc : Orientation c
  ha : Label a
  hb : Label b
  hs : Label s
  ht : Label t

abbrev Move (G : Type) := (G → Bit) × (G → Bit)

structure Valid (w : Move G) : Prop where
  fst : Label w.1
  snd : Label w.2

theorem valid_zero : Valid (0 : Move G) := ⟨zeroLabel,zeroLabel⟩

theorem Valid.add {u v : Move G} (hu : Valid u) (hv : Valid v) : Valid (u+v) :=
  ⟨hu.fst.add hv.fst,hu.snd.add hv.snd⟩

namespace Family

variable (F : Family G)
def word (u : Move G) := build F.c F.a F.b F.s F.t u.1 u.2
def left (d : G) := weights F.c F.a F.s (orient F.c F.a 0) d
def right (d : G) := weights F.c F.b F.t (orient F.c F.b 0) d

theorem paired {u : Move G} (hu : Valid u) : Paired (F.word u) :=
  build_paired F.hc F.hs F.ht hu.fst hu.snd

variable [Fintype G]

def value (d : G) (u : Move G) := total (signs (F.word u)) d
def cuts (d : G) (u : Move G) := cost (F.left d) d u.1 + cost (F.right d) d u.2

theorem expand (d : G) (u : Move G) :
    F.value d u = pairSum (orient F.c F.a u.1) F.s d + pairSum (orient F.c F.b u.2) F.t d := by
  rw [value, total, Fin.sum_univ_four, pairSum, pairSum, add_assoc (_+_)]
  unfold pairEdge
  rw [sum_add_distrib,sum_add_distrib]
  rfl

/-- Integer identity, with no assumption on the residues of the correlations. -/
theorem change {u : Move G} (hu : Valid u) (d : G) :
    F.value d u = F.value d 0 - 8 * F.cuts d u := by
  rw [expand,expand,cuts,left,right]
  have he (a w : G → Bit) : orient F.c a w = orient F.c a 0 + w := by
    simp [orient, add_comm]
  rw [he _ u.1, he _ u.2,
    pair_variation F.hc (F.hc.mirror F.ha zeroLabel) F.hs hu.fst,
    pair_variation F.hc (F.hc.mirror F.hb zeroLabel) F.ht hu.snd]
  change _ = pairSum (orient F.c F.a 0) F.s d + pairSum (orient F.c F.b 0) F.t d - _
  ring

theorem exact_iff {u : Move G} (hu : Valid u) :
    Hyp 0 (signs (F.word u)) ↔ ∀ d, d ≠ 0 → F.value d 0 = 8 * F.cuts d u := by
  constructor
  · intro h d hd
    have hz : F.value d u = 0 := h.zero d hd
    rw [F.change hu] at hz
    omega
  · intro h
    apply to_hyp (F.paired hu)
    intro d hd
    change F.value d u = _
    rw [F.change hu, h d hd, sub_self]

end Family

variable [Fintype G]

/-- Signed overlap of the cuts made by two flips. -/
def cross (w : G → ℤ) (d : G) (u v : G → Bit) :=
  ∑ x, w x * (ival (toggle u d x) * ival (toggle v d x))

omit [Fintype G] in
theorem toggle_add (u v : G → Bit) (d x : G) :
    toggle (u+v) d x = toggle u d x + toggle v d x := by
  simp only [toggle, Pi.add_apply, add_add_add_comm (u x) (v x)]

theorem cost_add (w : G → ℤ) (d : G) (u v : G → Bit) :
    cost w d (u+v) = cost w d u + cost w d v - 2 * cross w d u v := by
  simp only [cost, cross, toggle_add, ival_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact Fintype.sum_congr _ _ fun _ => by ring

theorem cross_cast_add (w : G → ℤ) (d : G) (u v t : G → Bit) :
    (cross w d (u+v) t : Bit) = cross w d u t + cross w d v t := by
  simp only [cross, Int.cast_sum, Int.cast_mul, ival_cast, toggle_add]
  simp only [add_mul, mul_add, sum_add_distrib]

theorem cross_swap (w : G → ℤ) (d : G) (u v : G → Bit) :
    cross w d u v = cross w d v u := by
  simp only [cross, mul_comm (ival (toggle u d _))]

namespace Family

variable (F : Family G)

def overlap (d : G) (u v : Move G) :=
  cross (F.left d) d u.1 v.1 + cross (F.right d) d u.2 v.2

theorem cuts_add (d : G) (u v : Move G) :
    F.cuts d (u+v) = F.cuts d u + F.cuts d v - 2 * F.overlap d u v := by
  simp only [cuts,Prod.fst_add,Prod.snd_add,cost_add,overlap]
  ring

theorem cuts_linear (d : G) (u v : Move G) :
    (F.cuts d (u+v) : Bit) = F.cuts d u + F.cuts d v := by
  rw [cuts_add, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    show (2 : Bit)=0 by decide, zero_mul, sub_zero]

theorem overlap_swap (d : G) (u v : Move G) :
    F.overlap d u v = F.overlap d v u := by
  rw [overlap, overlap, cross_swap _ _ u.1, cross_swap _ _ u.2]

theorem overlap_linear (d : G) (u v t : Move G) :
    (F.overlap d (u+v) t : Bit) = F.overlap d u t + F.overlap d v t := by
  simp only [overlap, Int.cast_add, Prod.fst_add, Prod.snd_add, cross_cast_add]
  abel

theorem polar {u v : Move G} (hu : Valid u) (hv : Valid v) (d : G) :
    F.value d (u+v) = F.value d u + F.value d v - F.value d 0 + 16 * F.overlap d u v := by
  rw [F.change (hu.add hv),F.change hu,F.change hv,F.cuts_add]
  ring

/-- Once the first test passes, each shift imposes one affine binary equation. -/
theorem mod16_shift {u : Move G} (hu : Valid u) (d : G) (h : 8 ∣ F.value d 0) :
    16 ∣ F.value d u ↔ (F.cuts d u : Bit) = ((F.value d 0 / 8 : ℤ) : Bit) := by
  rw [F.change hu, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

/-- The next test is quadratic on the solution space of the linear test.
The equation is phrased using the residual between a point and a translate. -/
theorem mod32_shift {u v : Move G} (hu : Valid u) (hv : Valid v) (d : G)
    (h₀ : 16 ∣ F.value d u) (hd : 16 ∣ F.value d v - F.value d 0) :
    32 ∣ F.value d (u+v) ↔
      ((F.value d u / 16 : ℤ) : Bit) +
      (((F.value d v - F.value d 0) / 16 : ℤ) : Bit) + (F.overlap d u v : Bit) = 0 := by
  rw [F.polar hu hv, ← Int.cast_add, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

variable [DecidableEq G]

theorem mod16_iff (ho : Odd (Fintype.card G)) {u : Move G} (hu : Valid u)
    (he : det F.s F.t F.a F.b = E) :
    ModOK (signs (F.word u)) 16 ↔
      ∀ d, d ≠ 0 → (F.cuts d u : Bit) = ((F.value d 0 / 8 : ℤ) : Bit) := by
  have h : ModOK (signs (F.word 0)) 8 :=
    (build_mod8 ho F.hc F.ha F.hb F.hs F.ht valid_zero.fst valid_zero.snd).mpr he
  exact forall_congr' fun d => forall_congr' fun hd => F.mod16_shift hu d (h d hd)

end Family

end TwoPair.Bin
