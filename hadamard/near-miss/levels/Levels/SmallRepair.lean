module

public import Levels.Exception

/-! A ten entry repair in every positive Hall form of order twelve. -/
@[expose] public section
namespace NearMiss.Levels.Twelve
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall
variable {n q : Nat} {X : Mat n} {R C : Finset (Fin n)}
  {r c : Large q -> Small} {D : LargeSquare q}

def corner : Mat 4 := Matrix.of fun i j => if Or (i = 0) (j = 0) then -1 else P i j

def square (r c : Large q -> Small) (D : LargeSquare q) : LargeSquare q :=
  Matrix.of fun i j => if And (r i = 0) (c j = 0) then -D i j else D i j

def repair (r c : Large q -> Small) (D : LargeSquare q) : Square q :=
  block corner P P r c (square r c D)

theorem diagonal (hc : Balanced c) (hs : FieldSums r c D) (hd : Signs D)
    (hq : q = 2) {i j : Large q} (hi : r i = 0) (hj : c j = 0) : D i j = 1 := by
  have h : (field c 0).sum (fun k => 1 - D i k) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc 0,hs.1 i 0,hi,ite_eq_left rfl,hq]
    decide
  have hn (k : Large q) (_ : Membership.mem (field c 0) k) : 0 <= 1 - D i k := by
    rcases hd i k with a|a <;> omega
  have := (sum_eq_zero_iff_of_nonneg hn).mp h j (mem_filter.mpr (And.intro (mem_univ _) hj))
  omega

theorem same_dot (hc : Balanced c) (hs : FieldSums r c D) (hd : Signs D)
    (hq : q = 2) (i j : Large q) :
    (univ.sum fun k => square r c D i k * square r c D j k) =
      univ.sum fun k => D i k * D j k := by
  have mixed (a b : Large q) (ha : r a = 0) (hb : Ne (r b) 0) :
      (univ.sum fun k => square r c D a k * square r c D b k) =
      univ.sum fun k => D a k * D b k := by
    have e (k : Large q) : square r c D a k * square r c D b k =
        D a k * D b k - (if c k = 0 then 2 * D b k else 0) := by
      by_cases h : c k = 0
      . simp [square,ha,hb,h,diagonal hc hs hd hq ha h]
        ring
      simp [square,h]
    simp only [e,sum_sub_distrib,<- sum_filter,<- mul_sum]
    have hh := hs.1 b 0
    rw [ite_eq_right hb.symm] at hh
    change _ - 2 * (field c 0).sum (D b) = _
    rw [hh,mul_zero,sub_zero]
  by_cases hi : r i = 0 <;> by_cases hj : r j = 0
  . apply sum_congr rfl
    intro k _
    by_cases h : c k = 0 <;> simp [square,hi,hj,h]
  . exact mixed i j hi hj
  . simpa only [mul_comm] using mixed j i hj hi
  simp [square,hi,hj]

theorem fields (hs : FieldSums r c D) (j : Large q) (a : Small) :
    (field c a).sum (square r c D j) =
      (if a = r j then (if r j = 0 then -2 else 2) else 0) := by
  have eq : (field c a).sum (square r c D j) =
      (field c a).sum (fun k => if And (r j = 0) (a = 0) then -D j k else D j k) := by
    apply sum_congr rfl
    intro k hk
    simp only [square,Matrix.of_apply,(mem_filter.mp hk).2]
  rw [eq]
  have hh := hs.1 j a
  by_cases hj : r j = 0
  . rw [hj] at hh
    by_cases ha : a = 0
    . subst a; simp [hj,hh]
    simp [hj,ha,hh]
  simp [hj,hh]

theorem gram (hc : Balanced c) (hs : FieldSums r c D) (hd : Signs D) (hq : q = 2) :
    repair r c D * (repair r c D).transpose =
      repairedBlock r c D * (repairedBlock r c D).transpose := by
  have small (i j : Small) : rowDot corner i j = rowDot repairCorner i j := by
    revert i j; decide +kernel
  have large (i j : Small) :
      (univ.sum fun k => P k i * P k j) = rowDot repairWing i j := by
    revert i j; decide +kernel
  have aux (i j : Small) :
      (univ.sum fun k => corner i k * P k j) + P i j * (if j = 0 then -2 else 2) =
      (univ.sum fun k => repairCorner i k * repairWing j k) + P i j * 2 := by
    revert i j; decide +kernel
  have sym (B : Square q) (i j : Index q) : (B * B.transpose) i j = (B * B.transpose) j i := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have mixed (i : Small) (j : Large q) :
      (repair r c D * (repair r c D).transpose) (.inl i) (.inr j) =
        (repairedBlock r c D * (repairedBlock r c D).transpose) (.inl i) (.inr j) := by
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.transpose_apply]
    change (univ.sum fun k => corner i k * P k (r j)) +
        (univ.sum fun k => P i (c k) * square r c D j k) =
      (univ.sum fun k => repairCorner i k * repairWing (r j) k) +
        (univ.sum fun k => P i (c k) * D j k)
    rw [weighted_field_sum c (P i) (square r c D j),weighted_field_sum c (P i) (D j)]
    simp only [fields hs,hs.1,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    simpa only [mul_ite] using aux i (r j)
  ext (i|i) (j|j)
  . simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.transpose_apply]
    exact congrArg (fun v => v + univ.sum fun k => P i (c k) * P j (c k)) (small i j)
  . exact mixed i j
  . rw [sym,sym (repairedBlock r c D),mixed]
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.transpose_apply]
  exact congr (congrArg (fun a : Int => fun b : Int => a+b) (large (r i) (r j))) (same_dot hc hs hd hq i j)

end NearMiss.Levels.Twelve
