module

public import NearMiss.Moments
public import NearMiss.Flip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! A bound on the change in energy when both partitions are homogeneous. -/
public section
namespace NearMiss.Cutoff

open Finset
variable {n : Nat} {X : Mat n}

theorem score_transpose (X : Mat n) (i j : Fin n) :
    score X.transpose j i = score X i j := by
  rw [score,score,intertwine X, Matrix.transpose_apply,Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Matrix.transpose_apply,defect_comm X.transpose j k,mul_comm]

theorem score_bound_row (hx : IsSign X) (hh : homogeneous X) (i j : Fin n) :
    4 * score X i j <= univ.sum (fun k => defect X i k ^ 2) := by
  have h := abs_score_le hx.transpose j i
  rw [Matrix.transpose_transpose,score_transpose] at h
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h)
    (by decide : (0:Int) <= 4)).trans (row_abs hh i)

/-- For homogeneous defects the score at any one entry costs at
least sixteen times its value in total squared error. -/
theorem homogeneous_score_bound (hx : IsSign X) (hr : homogeneous X)
    (hc : homogeneous X.transpose) (i j : Fin n) : 16*score X i j <= E X := by
  let f (a b : Fin n) := X i a * (defect X.transpose a b * X i b)
  have hf (a b : Fin n) : f a b = f b a := by
    unfold f
    rw [defect_comm X.transpose a b]
    ring
  have hrow (a : Fin n) : univ.sum (f a) = score X i a := by
    rw [<- score_transpose,score,Matrix.mul_apply,mul_sum]
    rfl
  have hz : f j j = 0 := by simp [f,defect_self hx.transpose]
  have hid := split_symmetric f j hf hz
  simp_rw [hrow] at hid
  rw [score_first hx] at hid
  have hlo : 4*((univ.erase j).sum fun a => (univ.erase j).sum (f a)) <=
      (univ.erase j).sum (fun a => (univ.erase j).sum fun b => defect X.transpose a b ^ 2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    have hab : |f a b| = |defect X.transpose a b| := by
      unfold f
      rw [abs_mul,abs_mul]
      rcases hx i a with ha|ha <;> rcases hx i b with hb|hb <;> simp [ha,hb]
    have h : f a b <= |defect X.transpose a b| := (le_abs_self _).trans_eq hab
    linarith [four_abs (hc a b)]
  have ht := score_bound_row hx.transpose hc j i
  rw [score_transpose] at ht
  rw [<- E_transpose hx,split_energy hx.transpose j]
  linarith [score_bound_row hx hr i j]

theorem singleton_flip (hx : IsSign X) {i : Fin n} (hn : Dvd.dvd 4 n) (hs : singletonSide X i)
    (j : Fin n) : homogeneous (flip X i j) := by
  have hit (k : Fin n) (hk : Ne k i) : Dvd.dvd 4 (defect (flip X i j) i k) := by
    have hp : Not (Dvd.dvd 4 (defect X i k)) := by simp [hs i k,hk]
    have he : Dvd.dvd 2 (defect X i k) := by
      have he' : Dvd.dvd (2:Int) (rowDot X i k - rowDot X i i) := by
        unfold rowDot
        rw [<- sum_sub_distrib]
        apply dvd_sum
        intro l _
        rcases hx i l with hi|hi <;> rcases hx k l with ht|ht <;> rw [hi,ht] <;> decide
      rw [hx.rowDot_self] at he'
      rw [defect_eq,ite_eq_right hk.symm]
      have h : Dvd.dvd (2:Int) n := by omega
      omega
    rw [defect_flip X i j k hk]
    rcases hx i j with hi|hi <;> rcases hx k j with ht|ht <;> rw [hi,ht] <;> omega
  intro a b
  by_cases ha : a = i
  case pos =>
    subst a
    by_cases hb : b = i
    case pos => simp [hb,defect_self (flip_sign hx i j)]
    exact hit b hb
  by_cases hb : b = i
  case pos => rw [hb,defect_comm]; exact hit a ha
  rw [defect_other _ _ _ _ _ ha hb]
  exact (hs a b).mpr (iff_of_false ha hb)

theorem homogeneous_dvd (hx : IsSign X) (hr : homogeneous X) :
    Dvd.dvd 16 (E X) := by
  rw [E_defect hx]
  apply dvd_sum
  intro i _
  apply dvd_sum
  intro j _
  exact pow_dvd_pow_of_dvd (hr i j) 2

end NearMiss.Cutoff
