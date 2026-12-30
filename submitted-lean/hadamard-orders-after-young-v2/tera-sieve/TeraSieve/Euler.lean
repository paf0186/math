import TeraSieve.Models

/-! Uniform comparison with the common product through the smallest cutoff.
See arXiv:2610.03707v2, Lemma 6.2, after (6.9). -/

open Finset Young.FM Real
noncomputable section
namespace Teravainen.Sieve

variable {k : Nat} {w z : Real}

def cost (k : Nat) : Real := 2 * 5 ^ size k

def common (k : Nat) (w : Real) : Real :=
  (Pr w).prod (beta (univ : Finset (Vertex k)))

lemma product_bound (a b : Nat) (P : Finset Nat) (T : Nat -> Finset (Vertex k))
    (hp : forall p, p IN P -> p.Prime) (hi : P <= Ioo a b) :
    |(P.prod fun p => beta (T p) p) - 1| <= exp (cost k / (a + 1 : Real)) - 1 := by
  have h := prod_near_one P (fun p => beta (T p) p - 1)
    (fun p => 5 ^ size k / (p : Real)^2) (fun p _ => by positivity)
    (fun p hm => beta_bound (hp p hm) (T p))
  simp only [show forall x : Real, 1 + (x - 1) = x from fun x => by ring] at h
  apply h.trans
  gcongr
  have he : (P.sum fun p => 5 ^ size k / (p : Real)^2) =
      5 ^ size k * (P.sum fun p => Inv.inv ((p : Real)^2)) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => div_eq_mul_inv _ _
  rw [he, cost, mul_comm 2, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans
    (sum_Ioo_inv_sq_le a b)

lemma common_bound (k : Nat) (w : Real) : |common k w| <= exp (cost k) := by
  have h := product_bound 0 (Nat.floor w + 1) (Pr w) (fun _ => (univ : Finset (Vertex k)))
    (fun _ hp => (mem_filter.mp hp).2) (by
      intro p hp
      exact mem_Ioo.mpr (And.intro (mem_filter.mp hp).2.pos (mem_range.mp (mem_filter.mp hp).1)))
  change |common k w - 1| <= _ at h
  rw [Nat.cast_zero, zero_add, div_one] at h
  rw [abs_le] at h
  rw [abs_le]
  constructor <;> linarith

lemma exp_error (x : Real) : exp x - 1 <= x * exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [<- exp_add, neg_add_cancel, exp_zero] at h
  linarith

lemma tail_bound (hw : 1 <= w) (z : Real) (t : Vertex k -> Real) :
    |((Pr z \ Pr w).prod fun p => beta (active t p) p) - 1| <=
      cost k / w * exp (cost k) := by
  have h := product_bound (Nat.floor w) (Nat.floor z + 1) (Pr z \ Pr w) (active t)
    (fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).2) (by
      intro p hp
      have ha := mem_sdiff.mp hp
      have hb := mem_filter.mp ha.1
      refine mem_Ioo.mpr (And.intro ?_ (mem_range.mp hb.1))
      by_contra! he
      exact ha.2 (mem_filter.mpr (And.intro (mem_range.mpr (Nat.lt_succ_iff.mpr he)) hb.2)))
  refine h.trans ((exp_error _).trans ?_)
  have hc : 0 <= cost k := by unfold cost; positivity
  have hw' : 0 < w := by linarith
  have hf := (Nat.lt_floor_add_one w).le
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  next => gcongr
  next =>
    apply exp_le_exp.mpr
    exact div_le_self hc (by simp)

lemma common_nonneg (k : Nat) (w : Real) : 0 <= common k w := by
  apply prod_nonneg
  intro p hp
  have h := (mem_filter.mp hp).2
  let _ : Fact p.Prime := Fact.mk h
  rw [beta_eq, Family.ep]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro y _
  apply prod_nonneg
  intro v _
  have h1 : (1 : Real) <= p := by exact_mod_cast h.one_lt.le
  split
  next => exact le_rfl
  next => exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)

def eulerCost (k : Nat) : Real := cost k * exp (cost k)

lemma eulerCost_nonneg (k : Nat) : 0 <= eulerCost k := by
  unfold eulerCost cost
  positivity

lemma constant_prod (k : Nat) (w : Real) :
    localProd w (fun _ : Vertex k => w) = common k w := by
  refine prod_congr rfl fun p hp => ?_
  rw [active, filter_true_of_mem (fun _ _ => hp)]

theorem euler_est (hw : 1 <= w) (hwz : w <= z) {t : Vertex k -> Real}
    (ht : forall v, w <= t v) :
    |localProd z t - common k w| <= eulerCost k * (common k w / w) := by
  have eq (p : Nat) (hp : p IN Pr w) : active t p = univ :=
    filter_true_of_mem fun v _ => pr_mono (ht v) hp
  have lo : ((Pr w).prod fun p => beta (active t p) p) = common k w :=
    prod_congr rfl fun p hp => by rw [eq p hp]
  rw [localProd, <- prod_sdiff (pr_mono hwz), lo, <- sub_one_mul, abs_mul]
  have h := tail_bound hw z t
  rw [abs_of_nonneg (common_nonneg k w)]
  refine (mul_le_mul_of_nonneg_right h (common_nonneg k w)).trans ?_
  unfold eulerCost
  exact le_of_eq (by ring)

end Teravainen.Sieve
