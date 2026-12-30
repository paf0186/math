module

public import NearMiss.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-! Equality in the degree bound on both axes. -/
@[expose] public section
namespace NearMiss.Levels

open Finset Cutoff
variable {n s : Nat} {X : Mat n} {i j : Fin n}

theorem memN : Iff (Membership.mem (neighbors X i) j) (Ne (defect X i j) 0) := by
  simp [neighbors]

theorem memA : Iff (Membership.mem (active X) i) (neighbors X i).Nonempty := by
  simp [active]

theorem symN (h : Membership.mem (neighbors X i) j) : Membership.mem (neighbors X j) i :=
  memN.mpr (by rw [defect_comm]; exact memN.mp h)

theorem subA (X : Mat n) (i : Fin n) : neighbors X i <= active X :=
  fun _ hj => active_of_ne (memN.mp (symN hj))

theorem costN (X : Mat n) (i : Fin n) :
    (neighbors X i).sum (fun j => defect X i j ^ 2) = cost X i := by
  apply sum_subset (subset_univ _)
  intro j _ hj
  simp [show defect X i j = 0 from by_contra fun he => hj (memN.mpr he)]

theorem sum_cost (hx : IsSign X) : (active X).sum (cost X) = E X := by
  rw [E_defect hx]
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [<- costN,not_nonempty_iff_eq_empty.mp (fun h => hi (memA.mpr h)),sum_empty]

theorem four_sq (hr : homogeneous X) (h : Membership.mem (neighbors X i) j) :
    16 <= defect X i j ^ 2 := by
  have := memN.mp h
  have := hr i j
  have ha : 4 <= |defect X i j| := by
    have := abs_le.mp (le_refl |defect X i j|)
    omega
  linarith [four_abs (hr i j)]

theorem cost_ge (hr : homogeneous X) (i : Fin n) :
    16 * ((neighbors X i).card : Int) <= cost X i := by
  rw [<- costN, mul_comm, <- nsmul_eq_mul, <- sum_const]
  exact sum_le_sum (fun _ h => four_sq hr h)

theorem price_ge (hx : IsSign X) (hr : homogeneous X) (hi : Membership.mem (active X) i) :
    16 * (n:Int) <= cost X i * ((active X.transpose).card:Int) := by
  linarith [degree_bound hx hi, mul_le_mul_of_nonneg_right (cost_ge hr i)
    (Int.natCast_nonneg (active X.transpose).card)]

theorem count_le (hx : IsSign X) (hr : homogeneous X) (hn : 0 < n)
    (he : E X = 16 * (n:Int)) : (active X).card <= (active X.transpose).card := by
  have h := sum_le_sum (s := active X) (fun _ hi => price_ge hx hr hi)
  rw [sum_const,nsmul_eq_mul,<- sum_mul,sum_cost hx,he,mul_comm (16 * (n:Int))] at h
  have := le_of_mul_le_mul_right h (by omega : 0 < 16 * (n:Int))
  omega

theorem exact_cost (hx : IsSign X) (hr : homogeneous X) (he : E X = 16 * (n:Int))
    (hb : (active X).card = (active X.transpose).card) (hi : Membership.mem (active X) i) :
    cost X i * ((active X.transpose).card:Int) = 16 * (n:Int) := by
  have h : (active X).sum (fun k => cost X k * ((active X.transpose).card:Int)
      - 16 * (n:Int)) = 0 := by
    rw [sum_sub_distrib,<- sum_mul,sum_const,nsmul_eq_mul,sum_cost hx,he,hb]
    ring
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ h' => sub_nonneg.mpr (price_ge hx hr h'))).mp h i hi)

theorem exact_degree (hx : IsSign X) (hr : homogeneous X) (he : E X = 16 * (n:Int))
    (hb : (active X).card = (active X.transpose).card) (hi : Membership.mem (active X) i) :
    (neighbors X i).card * (active X.transpose).card = n := by
  have h : ((neighbors X i).card:Int) * ((active X.transpose).card:Int) = (n:Int) := by
    linarith [degree_bound hx hi,exact_cost hx hr he hb hi,
      mul_le_mul_of_nonneg_right (cost_ge hr i) (Int.natCast_nonneg (active X.transpose).card)]
  exact_mod_cast h

structure Regular (X : Mat n) (s : Nat) : Prop where
  sign : IsSign X
  bal : (active X).card = (active X.transpose).card
  size : s * (active X).card = n
  degree : forall i, Membership.mem (active X) i -> (neighbors X i).card = s
  entry : forall i j, Membership.mem (neighbors X i) j -> |defect X i j| = 4
  mass : forall i, Membership.mem (active X) i ->
    cost X i * ((active X.transpose).card:Int) = 16 * (n:Int)

theorem regular_of_size (hx : IsSign X) (hr : homogeneous X) (he : E X = 16 * (n:Int))
    (hb : (active X).card = (active X.transpose).card) (hs : s * (active X).card = n) :
    Regular X s := by
  refine Regular.mk hx hb hs ?_ ?_ (fun _ hi => exact_cost hx hr he hb hi)
  . intro i hi
    have h := exact_degree hx hr he hb hi
    rw [<- hb] at h
    exact Nat.eq_of_mul_eq_mul_right (card_pos.mpr (Exists.intro _ hi)) (h.trans hs.symm)
  intro i j hj
  have hi := active_of_ne (memN.mp hj)
  have hp : 0 < ((active X.transpose).card:Int) := by
    rw [<- hb]
    exact_mod_cast card_pos.mpr (Exists.intro _ hi)
  have hc : cost X i = ((neighbors X i).card:Int) * 16 := by
    have u : ((neighbors X i).card:Int)*((active X.transpose).card:Int) = n := by
      exact_mod_cast exact_degree hx hr he hb hi
    apply le_antisymm <;> apply le_of_mul_le_mul_right _ hp <;>
      linarith [exact_cost hx hr he hb hi]
  have h : (neighbors X i).sum (fun k => defect X i k ^ 2 - 16) = 0 := by
    rw [sum_sub_distrib,costN,sum_const,nsmul_eq_mul,hc,sub_self]
  have hsq := (sum_eq_zero_iff_of_nonneg (fun _ hk =>
    sub_nonneg.mpr (four_sq hr hk))).mp h j hj
  nlinarith [sq_abs (defect X i j),abs_nonneg (defect X i j)]

theorem regular_both (hx : IsSign X) (hr : homogeneous X) (hc : homogeneous X.transpose)
    (hn : 0 < n) (he : E X = 16 * (n:Int)) :
    Exists fun s => And (Regular X s) (Regular X.transpose s) := by
  have ht := (E_transpose hx).trans he
  have hb : (active X).card = (active X.transpose).card := by
    have h := count_le hx.transpose hc hn ht
    rw [Matrix.transpose_transpose] at h
    exact le_antisymm (count_le hx hr hn he) h
  have ha : (active X).Nonempty := by
    by_contra h
    have h' := sum_cost hx
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at h'
    omega
  cases ha with | intro i hi =>
    have hs := exact_degree hx hr he hb hi
    exact Exists.intro _ (And.intro (regular_of_size hx hr he hb (by rw [hb]; exact hs))
      (regular_of_size hx.transpose hc ht (by rw [Matrix.transpose_transpose,hb]) hs))

end NearMiss.Levels
