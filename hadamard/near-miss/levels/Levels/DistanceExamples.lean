module

public import Levels.Distance
import Mathlib.Tactic

/-! Concrete matrices and repair witnesses from the finite census. -/

@[expose] public section

namespace Levels.DistanceExamples

open Finset NearMiss

def unpack {n : Nat} (rows : Array Nat) : Mat n := Matrix.of fun i j =>
  if (rows[i.val]?.getD 0).testBit j.val then -1 else 1

private theorem unpack_sign {n : Nat} (rows : Array Nat) : IsSign (unpack (n := n) rows) := by
  intro i j
  simp only [unpack, Matrix.of_apply]
  split <;> simp

def cut (n : Nat) : Finset (Fin n) := univ.filter (fun i => i.val < 4)

def X12 : Mat 12 := unpack #[0x031, 0x0c2, 0x304, 0xc08, 0x541, 0xa81,
  0x612, 0x922, 0x4a4, 0x854, 0x198, 0x268]
def H12 : Mat 12 := unpack #[0x039, 0x0ca, 0x30c, 0xc0f, 0x541, 0xa81,
  0x612, 0x922, 0x4a4, 0x854, 0xd98, 0xe68]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem defect12 : PositiveHallDefect X12 (cut 12) (cut 12) := by
  refine PositiveHallDefect.mk ?_ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ ?_
  . exact unpack_sign _
  . intro i j
    have h (i j : Fin 12) : rowDot X12 i j =
        (if i = j then (12 : Int) else 0) + (if Iff (i.val < 4) (j.val < 4) then 0 else 2) := by
      revert i j
      decide +kernel
    rw [Cutoff.defect_eq, h]
    simp only [Nat.cast_ofNat, add_sub_cancel_left, cut, mem_filter, mem_univ, true_and]
  . intro i j
    have h (i j : Fin 12) : rowDot X12.transpose i j =
        (if i = j then (12 : Int) else 0) + (if Iff (i.val < 4) (j.val < 4) then 0 else 2) := by
      revert i j
      decide +kernel
    rw [Cutoff.defect_eq, h]
    simp only [Nat.cast_ofNat, add_sub_cancel_left, cut, mem_filter, mem_univ, true_and]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem witness12 : And (IsHadamard H12) (d X12 H12 = 10) := by
  refine And.intro ?_ (by decide +kernel)
  refine And.intro ?_ ?_
  . exact unpack_sign _
  . ext i j
    rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    revert i j
    decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem columnData12 : TwelveColumnData X12 (cut 12) (cut 12) := by
  refine TwelveColumnData.mk ?_ ?_ ?_ ?_ ?_
  . decide +kernel
  . decide +kernel
  . decide +kernel
  . decide +kernel
  . intro c e hc he hne
    apply disjoint_left.mpr
    have h : forall (c e i : Fin 12), Membership.mem (cut 12) c ->
        Membership.mem (cut 12) e -> Ne c e ->
        Membership.mem (largeRowsOfSign X12 (cut 12) c (-1)) i ->
        Not (Membership.mem (largeRowsOfSign X12 (cut 12) e (-1)) i) := by
      decide +kernel
    exact fun i => h c e i hc he hne

theorem nearest12 : minDist X12 = 10 := by
  have h := minDist_spec X12 (Exists.intro H12 witness12.1)
  apply le_antisymm (h.2 (Exists.intro H12 witness12))
  cases h.1 with
  | intro Y hY =>
    rw [<- hY.2]
    exact columnData12.distance_lower defect12 hY.1

def X20 : Mat 20 := unpack #[0x000f1, 0x00f02, 0x0f004, 0xf0008, 0x33311, 0x3cc21, 0xc3c41, 0xcc381, 0x55162, 0xaa262,
  0x99492, 0x66892, 0x616a4, 0x929a4, 0xa4554, 0x58a54, 0x166c8, 0x299c8, 0x4a538, 0x85a38]
def H20 : Mat 20 := unpack #[0x000f1, 0x00f07, 0x0f00d, 0xf000b, 0x33310, 0x3cc20, 0xc3c40, 0xcc380, 0x55166, 0xaa266,
  0x99496, 0x66896, 0x616ac, 0x929ac, 0xa455c, 0x58a5c, 0x166ca, 0x299ca, 0x4a53a, 0x85a3a]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem defect20 : PositiveHallDefect X20 (cut 20) (cut 20) := by
  refine PositiveHallDefect.mk ?_ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ ?_
  . exact unpack_sign _
  . intro i j
    have h (i j : Fin 20) : rowDot X20 i j =
        (if i = j then (20 : Int) else 0) + (if Iff (i.val < 4) (j.val < 4) then 0 else 2) := by
      revert i j
      decide +kernel
    rw [Cutoff.defect_eq, h]
    simp only [Nat.cast_ofNat, add_sub_cancel_left, cut, mem_filter, mem_univ, true_and]
  . intro i j
    have h (i j : Fin 20) : rowDot X20.transpose i j =
        (if i = j then (20 : Int) else 0) + (if Iff (i.val < 4) (j.val < 4) then 0 else 2) := by
      revert i j
      decide +kernel
    rw [Cutoff.defect_eq, h]
    simp only [Nat.cast_ofNat, add_sub_cancel_left, cut, mem_filter, mem_univ, true_and]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem witness20 : And (IsHadamard H20) (d X20 H20 = 22) := by
  refine And.intro ?_ (by decide +kernel)
  refine And.intro ?_ ?_
  . exact unpack_sign _
  . ext i j
    rw [<- rowDot_eq_mul, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    revert i j
    decide +kernel

end Levels.DistanceExamples
