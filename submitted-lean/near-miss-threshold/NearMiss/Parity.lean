module

public import NearMiss.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! Parity partitions, their compatibility and the cost of a strict
excess over the minimum correlation on a pair. -/
@[expose] public section
namespace NearMiss.Cutoff

open Finset
variable {n : Nat} {X : Mat n} {s : Finset (Fin n)}

def weight (X : Mat n) (i : Fin n) : Int :=
  univ.sum fun j => if X i j = -1 then (1:Int) else 0

def total (X : Mat n) : Int := univ.sum (weight X)

def base (s : Finset (Fin n)) (i j : Fin n) : Int :=
  if Iff (Membership.mem s i) (Membership.mem s j) then 0 else 2

structure Partition (X : Mat n) (s : Finset (Fin n)) : Prop where
  small : 2*s.card <= n
  parity : (s.card:Int) % 2 = total X % 2
  dots : forall i j, Dvd.dvd 4 (defect X i j - base s i j)

theorem total_transpose (X : Mat n) : total X.transpose = total X := by
  unfold total weight
  rw [sum_comm]
  rfl

private theorem parity_dot (hx : IsSign X) (hn : Dvd.dvd 4 n) (i j : Fin n) :
    Dvd.dvd 4 (defect X i j + 2 * weight X i + 2 * weight X j) := by
  have h : Dvd.dvd 4 (univ.sum fun k => X i k * X j k - 1 +
      2*(if X i k = -1 then (1:Int) else 0) + 2*(if X j k = -1 then (1:Int) else 0)) := by
    apply dvd_sum
    intro k _
    rcases hx i k with a|a <;> rcases hx j k with b|b <;> rw [a,b] <;> decide
  simp only [sum_add_distrib,sum_sub_distrib,<- mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,mul_one] at h
  change Dvd.dvd 4 (rowDot X i j - (n:Int) + 2 * weight X i + 2 * weight X j) at h
  rw [defect_eq]
  split <;> omega

theorem partition_exists (hx : IsSign X) (hn : Dvd.dvd 4 n) :
    Exists (Partition X) := by
  let p := univ.filter (fun i => weight X i % 2 = 1)
  have hp (i : Fin n) : Iff (Membership.mem p i) (weight X i % 2 = 1) := by simp [p]
  have hm : (p.card:Int)%2 = total X % 2 := by
    have h : Dvd.dvd (2:Int) (univ.sum fun i =>
        (if Membership.mem p i then (1:Int) else 0) - weight X i) := by
      apply dvd_sum
      intro i _
      rw [if_congr (hp i) rfl rfl]
      split <;> omega
    rw [sum_sub_distrib,sum_ite_mem_eq _ (fun _ => (1:Int)),sum_const,nsmul_eq_mul,mul_one] at h
    change Dvd.dvd 2 ((p.card:Int) - total X) at h
    omega
  have hd (i j : Fin n) : Dvd.dvd 4 (defect X i j - base p i j) := by
    have h := parity_dot hx hn i j
    simp only [base,hp]
    split <;> omega
  by_cases h : 2*p.card <= n
  case pos => exact Exists.intro p (Partition.mk h hm hd)
  have hc := card_add_card_compl p
  rw [Fintype.card_fin] at hc
  refine Exists.intro (compl p) (Partition.mk (by omega) (by omega) ?_)
  intro i j
  simpa only [base,mem_compl,not_iff_not] using hd i j

theorem Partition.empty (h : Partition X s) (he : s.card = 0) : homogeneous X := by
  intro i j
  simpa [base,card_eq_zero.mp he] using h.dots i j

theorem Partition.single (h : Partition X s) (he : s.card = 1) :
    Exists (singletonSide X) := by
  cases card_eq_one.mp he with
  | intro i hi =>
    refine Exists.intro i ?_
    intro a b
    have d := h.dots a b
    simp only [base,hi,mem_singleton] at d
    split at d <;> omega

private def excess (X : Mat n) (s : Finset (Fin n)) (i j : Fin n) :=
  defect X i j ^ 2 - base s i j ^ 2

private theorem cost_pair (hp : Partition X s) (i j : Fin n) :
    Or (And (excess X s i j = 0) (|defect X i j| = base s i j))
      (16 <= excess X s i j) := by
  have h := hp.dots i j
  have hd : Or (base s i j = 0) (base s i j = 2) := by unfold base; split <;> simp
  unfold excess
  by_cases ht : |defect X i j| = base s i j
  case pos =>
    exact Or.inl (And.intro (by rw [<- ht,sq_abs,sub_self]) ht)
  right
  have hz := abs_le.mp (le_refl |defect X i j|)
  have ha : base s i j + 4 <= |defect X i j| := by
    rcases le_total 0 (defect X i j) with h0|h0
    . rw [abs_of_nonneg h0] at ht; rw [abs_of_nonneg h0]; omega
    . rw [abs_of_nonpos h0] at ht; rw [abs_of_nonpos h0]; omega
  have hn : 0 <= base s i j := by omega
  nlinarith [sq_abs (defect X i j)]

private theorem ex_nonneg (hp : Partition X s) (i j : Fin n) : 0 <= excess X s i j := by
  rcases cost_pair hp i j with h|h <;> omega

private theorem base_sum (s : Finset (Fin n)) :
    (univ.sum fun i => univ.sum fun j => base s i j ^ 2) =
      8*(s.card:Int)*((n:Int)-s.card) := by
  have ha (i : Fin n) (hi : Membership.mem s i) :
      (univ.sum fun j => base s i j ^ 2) = ((compl s).card:Int)*4 := by
    have he (j : Fin n) : base s i j ^ 2 =
        if Membership.mem (compl s) j then 4 else 0 := by
      by_cases h : Membership.mem s j <;> simp [base,hi,h]
    simp_rw [he]
    rw [sum_ite_mem_eq _ (fun _ => (4:Int)),sum_const,nsmul_eq_mul]
  have hb (i : Fin n) (hi : Membership.mem (compl s) i) :
      (univ.sum fun j => base s i j ^ 2) = (s.card:Int)*4 := by
    have he (j : Fin n) : base s i j ^ 2 =
        if Membership.mem s j then 4 else 0 := by
      by_cases h : Membership.mem s j <;> simp [base,mem_compl.mp hi,h]
    simp_rw [he]
    rw [sum_ite_mem_eq _ (fun _ => (4:Int)),sum_const,nsmul_eq_mul]
  have h := card_add_card_compl s
  rw [Fintype.card_fin] at h
  rw [<- sum_add_sum_compl s,sum_congr rfl ha,sum_congr rfl hb,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,show ((compl s).card:Int) = (n:Int)-s.card from by omega]
  ring

private theorem excess_sum (hx : IsSign X) (s : Finset (Fin n)) :
    (univ.sum fun i => univ.sum (excess X s i)) = E X - 8*(s.card:Int)*((n:Int)-s.card) := by
  unfold excess
  simp only [sum_sub_distrib,base_sum,E_defect hx]

theorem Partition.le_two (hp : Partition X s) (hx : IsSign X)
    (hn : 12 <= n) (he : E X < 16*(n:Int)) : s.card <= 2 := by
  have h : 0 <= (univ.sum fun i => univ.sum (excess X s i)) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => ex_nonneg hp i j
  rw [excess_sum hx] at h
  by_contra hl
  have hs := hp.small
  have hi : 0 <= (s.card:Int)-3 := by omega
  have hj : 0 <= (n:Int)-s.card-3 := by omega
  nlinarith [mul_nonneg hi hj]

theorem Partition.pair (hp : Partition X s) (hx : IsSign X)
    (he : E X < 16*(n:Int)) (hs : s.card = 2) : pairSide X s := by
  refine And.intro hs ?_
  intro i j
  rcases cost_pair hp i j with h|h
  . exact h.2
  have hn : Ne i j := by
    intro h'
    subst j
    simp [excess,base,defect_self hx] at h
  have heq : excess X s j i = excess X s i j := by
    unfold excess base
    rw [defect_comm X j i]
    by_cases hi : Membership.mem s i <;> by_cases hj : Membership.mem s j <;> simp [hi,hj]
  have hp' (a b : Fin n) : excess X s a b <= univ.sum (excess X s a) :=
    single_le_sum (f := excess X s a) (fun k _ => ex_nonneg hp a k) (mem_univ b)
  have u : univ.sum (excess X s i) + univ.sum (excess X s j) <=
      univ.sum (fun a => univ.sum (excess X s a)) := by
    rw [<- sum_pair (f := fun a => univ.sum (excess X s a)) hn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
      sum_nonneg fun b _ => ex_nonneg hp a b
  rw [excess_sum hx,hs] at u
  push_cast at u
  exfalso
  linarith [hp' i j,hp' j i]

end NearMiss.Cutoff
