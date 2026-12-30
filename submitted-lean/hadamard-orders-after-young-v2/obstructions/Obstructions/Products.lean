import Obstructions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Counting products in Farrell, 2612.09452v1, Section 7.2.

We use only finite sums. At height X we need only generators up to X,
and for each generator above one we need only finitely many powers.
The bound for the resulting finite Euler product is uniform in X.
-/

namespace Obstructions

open Finset

local notation:50 x:51 " IN " t:51 => Membership.mem t x

private theorem geom_bound {r : Real} (hr : 0 <= r) (hr' : r < 1) (n : Nat) :
    (range n).sum (fun i => r ^ i) <= 1 / (1 - r) := by
  have h := sub_pos.mpr hr'
  apply le_of_mul_le_mul_right _ h
  rw [geom_sum_mul_neg, (isUnit_iff_ne_zero.mpr h.ne').div_mul_cancel]
  exact sub_le_self _ (pow_nonneg hr n)

/-- The contribution from (2^n, 2^(n+1)] decays geometrically. -/
private theorem shell_bound {e C : Real} (he : 0 < e) (n : Nat) (S : Finset Real)
    (hS : forall d, d IN S -> 2 ^ n < d)
    (hcard : (S.card : Real) <= C * ((2 : Real) ^ (n + 1)) ^ (e / 2)) :
    S.sum (fun d => d ^ (-e)) <=
      C * 2 ^ (e / 2) * ((2 : Real) ^ (-(e / 2))) ^ n := by
  have h2 : (0 : Real) < 2 := by norm_num
  calc
    _ <= (S.card : Real) * ((2 : Real) ^ n) ^ (-e) := by
      rw [<- nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun d hd =>
        Real.rpow_le_rpow_of_nonpos (pow_pos h2 n) (hS d hd).le (neg_nonpos.mpr he.le)
    _ <= C * ((2 : Real) ^ (n + 1)) ^ (e / 2) * ((2 : Real) ^ n) ^ (-e) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (pow_nonneg h2.le n) _)
    _ = _ := by
      rw [pow_succ, Real.mul_rpow (pow_nonneg h2.le n) h2.le,
        Real.rpow_pow_comm h2.le, show -(e / 2) = e / 2 + -e by ring,
        Real.rpow_add (pow_pos h2 n)]
      ring

private theorem dyadic_bound {D : Set Real} (hD : Sparse D) {e : Real} (he : 0 < e) :
    exists B : Real, forall (n : Nat) (S : Finset Real),
      (forall d, d IN S -> d IN D /\ 1 < d /\ d <= 2 ^ n) ->
      S.sum (fun d => d ^ (-e)) <= B := by
  have he' := half_pos he
  cases hD _ he' with | intro C hC =>
  let r := (2 : Real) ^ (-(e / 2))
  have hr : 0 <= r := Real.rpow_nonneg (by norm_num) _
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr he')
  have hC' : 0 <= C := zero_le_one.trans hC.1
  refine Exists.intro (C * 2 ^ (e / 2) * (1 / (1 - r))) ?_
  intro n S hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geom_bound hr hr' n)
    (mul_nonneg hC' (Real.rpow_nonneg (by norm_num) _)))
  induction n generalizing S with
  | zero =>
    have h : S = {} := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hd' := (hS d hd).2
      exact hd'.1.not_ge (by simpa using hd'.2)
    simp [h]
  | succ n ih =>
    let p := fun d : Real => d <= 2 ^ n
    rw [<- sum_filter_add_sum_filter_not S p, sum_range_succ, mul_add]
    apply add_le_add
    next =>
      apply ih
      intro d hd
      have hd' := mem_filter.mp hd
      exact And.intro (hS d hd'.1).1 (And.intro (hS d hd'.1).2.1 hd'.2)
    next =>
      apply shell_bound he
      next => exact fun d hd => lt_of_not_ge (mem_filter.mp hd).2
      have ht : (1 : Real) <= 2 ^ (n + 1) := by
        rw [<- Real.rpow_natCast]
        exact Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
      cases hC.2 _ ht with | intro F hF =>
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hF.1
      intro d hd
      have hd' := hS d (mem_filter.mp hd).1
      exact hF.2 d hd'.1 hd'.2.2

/-- Include 2 in the minimum in case there are no generators in (1,2]. -/
private theorem gap {D : Set Real} (hD : Sparse D) :
    exists b : Real, 1 < b /\ forall d, d IN D -> 1 < d -> b <= d := by
  have h2 : (1 : Real) < 2 := by norm_num
  cases hD 1 zero_lt_one with | intro C hC =>
  cases hC.2 2 h2.le with | intro F hF =>
  let T := insert 2 (F.filter fun d => 1 < d)
  have ht : (2 : Real) IN T := mem_insert_self _ _
  have hT : T.Nonempty := Exists.intro _ ht
  refine Exists.intro (T.min' hT) (And.intro ?_ ?_)
  next =>
    rcases mem_insert.mp (T.min'_mem hT) with h | h
    next => rw [h]; exact h2
    next => exact (mem_filter.mp h).2
  intro d hd hd'
  rcases le_total d 2 with h | h
  next => exact T.min'_le _ (mem_insert_of_mem (mem_filter.mpr (And.intro (hF.2 d hd h) hd')))
  next => exact (T.min'_le _ ht).trans h

/-- A uniform bound on the geometric sums controls each Euler factor
by an exponential with exponent proportional to the first power. -/
private theorem geom_exp {r K : Real} (hr : 0 <= r) (hr' : r < 1)
    (hK : 1 / (1 - r) <= K) (n : Nat) :
    (range n).sum (fun i => r ^ i) <= Real.exp (K * r) := by
  have h := (isUnit_iff_ne_zero.mpr (sub_pos.mpr hr').ne').div_mul_cancel (1 : Real)
  calc
    _ <= 1 / (1 - r) := geom_bound hr hr' n
    _ = 1 / (1 - r) * r + 1 := by rw [mul_sub, mul_one] at h; exact sub_eq_iff_eq_add'.mp h
    _ <= K * r + 1 := add_le_add_left (mul_le_mul_of_nonneg_right hK hr) _
    _ <= _ := Real.add_one_le_exp _

/-- Distinct factorizations can give the same product. Counting each
factorization separately only increases the sum. -/
private theorem image_bound {d e : Real} (hd : 0 < d) (n : Nat)
    (F : Finset Real) (hF : forall y, y IN F -> 1 <= y) :
    (((range n).product F).image (fun p => d ^ p.1 * p.2)).sum (fun x => x ^ (-e)) <=
      (range n).sum (fun i => (d ^ (-e)) ^ i) * F.sum (fun y => y ^ (-e)) := by
  refine le_trans (sum_image_le_of_nonneg ?_) ?_
  next =>
    intro x hx
    cases mem_image.mp hx with | intro p hp =>
    rw [<- hp.2]
    exact Real.rpow_nonneg (mul_nonneg (pow_nonneg hd.le _)
      (zero_le_one.trans (hF _ (mem_product.mp hp.1).2))) _
  erw [sum_product, sum_mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun y hy => ?_
  exact (Real.mul_rpow (pow_nonneg hd.le i) (zero_le_one.trans (hF y hy))).trans
    (by rw [Real.rpow_pow_comm hd.le])

private theorem product_ge_one {D : Set Real} (hD : forall d, d IN D -> 1 <= d)
    {x : Real} (hx : x IN Submonoid.closure D) : 1 <= x := by
  induction hx using Submonoid.closure_induction with
  | mem d hd => exact hD d hd
  | one => exact le_rfl
  | mul _ _ _ _ ha hb => exact one_le_mul_of_one_le_of_one_le ha hb

/-- Adjoin one generator d at a time. Write each product as d^i * y,
where y is generated by the old set and d^i, y are both at most X. -/
private theorem finite_products {e K : Real} (he : 0 < e) (X : Real) (S : Finset Real)
    (hS : forall d, d IN S -> 1 < d /\ 1 / (1 - d ^ (-e)) <= K) :
    exists F : Finset Real, (forall y, y IN F -> 1 <= y) /\
      F.sum (fun y => y ^ (-e)) <= Real.exp (K * S.sum (fun d => d ^ (-e))) /\
      forall x, x IN Submonoid.closure (S : Set Real) -> x <= X -> x IN F := by
  induction S using Finset.induction_on with
  | empty =>
    refine Exists.intro {1} (And.intro ?_ (And.intro ?_ ?_))
    next => simp
    next => simp
    next => simp
  | @insert d S hd ih =>
    have hd' := hS d (mem_insert_self _ _)
    have hd0 := zero_lt_one.trans hd'.1
    have hS' := fun x (hx : x IN S) => hS x (mem_insert_of_mem hx)
    cases ih hS' with | intro F hF =>
    cases pow_unbounded_of_one_lt X hd'.1 with | intro N hN =>
    let f := fun p : Prod Nat Real => d ^ p.1 * p.2
    have hpow (i : Nat) : 1 <= d ^ i := by
      rw [<- Real.rpow_natCast]
      exact Real.one_le_rpow hd'.1.le (Nat.cast_nonneg _)
    refine Exists.intro (((range N).product F).image f) (And.intro ?_ (And.intro ?_ ?_))
    next =>
      intro x hx
      cases mem_image.mp hx with | intro p hp =>
      rw [<- hp.2]
      exact one_le_mul_of_one_le_of_one_le (hpow _) (hF.1 _ (mem_product.mp hp.1).2)
    next =>
      rw [sum_insert hd, mul_add, Real.exp_add]
      have hr := Real.rpow_nonneg hd0.le (-e)
      have hr' := Real.rpow_lt_one_of_one_lt_of_neg hd'.1 (neg_lt_zero.mpr he)
      exact (image_bound hd0 N F hF.1).trans
        (mul_le_mul_of_nonneg (geom_exp hr hr' hd'.2 N) hF.2.1
          (sum_nonneg fun i _ => pow_nonneg hr i) (Real.exp_pos _).le)
    intro x hx hX
    rw [coe_insert, Set.insert_eq, Submonoid.closure_union] at hx
    cases Submonoid.mem_sup.mp hx with | intro a ha =>
    cases Submonoid.mem_closure_singleton.mp ha.1 with | intro i hi =>
    cases ha.2 with | intro y hy =>
    have hy1 := product_ge_one (fun z hz => (hS' z hz).1.le) hy.1
    have hxy : d ^ i * y = x := by rw [hi, hy.2]
    have hle := hxy.le.trans hX
    have hi' : d ^ i < d ^ N :=
      lt_of_le_of_lt ((le_mul_of_one_le_right (pow_nonneg hd0.le _) hy1).trans hle) hN
    have hiN : i < N := by
      rw [<- Real.rpow_natCast, <- Real.rpow_natCast] at hi'
      exact Nat.cast_lt.mp ((Real.rpow_lt_rpow_left_iff hd'.1).mp hi')
    have hyX := (le_mul_of_one_le_left (zero_le_one.trans hy1) (hpow i)).trans hle
    exact mem_image.mpr (Exists.intro (i, y) (And.intro
      (mem_product.mpr (And.intro (mem_range.mpr hiN) (hF.2.2 y hy.1 hyX))) hxy))

/-- The factor 1 can be omitted, and a product up to X cannot use a
factor larger than X. -/
private theorem restrict_generators {D : Set Real} (hD : forall d, d IN D -> 1 <= d)
    {X : Real} {S : Finset Real} (hS : forall d, d IN D -> 1 < d -> d <= X -> d IN S)
    {x : Real} (hx : x IN Submonoid.closure D) :
    x <= X -> x IN Submonoid.closure (S : Set Real) := by
  induction hx using Submonoid.closure_induction with
  | mem d hd =>
    intro h
    rcases (hD d hd).eq_or_lt with h1 | h1
    next => rw [<- h1]; exact one_mem _
    next => exact Submonoid.subset_closure (hS d hd h1 h)
  | one => exact fun _ => one_mem _
  | mul a b ha hb ia ib =>
    intro h
    have ha' := product_ge_one hD ha
    have hb' := product_ge_one hD hb
    exact mul_mem (ia ((le_mul_of_one_le_right (zero_le_one.trans ha') hb').trans h))
      (ib ((le_mul_of_one_le_left (zero_le_one.trans hb') ha').trans h))

private theorem count_by_weight {e X : Real} (he : 0 < e) (hX : 1 <= X)
    (F : Finset Real) (hF : forall y, y IN F -> 1 <= y) :
    ((F.filter fun y => y <= X).card : Real) <= F.sum (fun y => y ^ (-e)) * X ^ e := by
  let T := F.filter fun y => y <= X
  calc
    _ = T.sum (fun _ => (1 : Real)) := by simp [T]
    _ <= T.sum (fun y => y ^ (-e) * X ^ e) := by
      refine sum_le_sum fun y hy => ?_
      have hy' := mem_filter.mp hy
      have hy0 := zero_lt_one.trans_le (hF y hy'.1)
      calc
        (1 : Real) = y ^ (-e) * y ^ e := by rw [<- Real.rpow_add hy0, neg_add_cancel, Real.rpow_zero]
        _ <= _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0.le hy'.2 he.le)
          (Real.rpow_nonneg hy0.le _)
    _ <= _ := by
      rw [<- sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hX) _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y hy _ =>
        Real.rpow_nonneg (zero_le_one.trans (hF y hy)) _

/-- Farrell, 2612.09452v1, Theorem 7.2, counting products of sparse factors. -/
theorem sparse_products : ProductsClaim := by
  classical
  intro D h1 hD e he
  cases dyadic_bound hD he with | intro B hB =>
  cases gap hD with | intro b hb =>
  let K := 1 / (1 - b ^ (-e))
  have hb' := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb.1 (neg_lt_zero.mpr he))
  have hK : 0 <= K := div_nonneg zero_le_one hb'.le
  have hB' : 0 <= B := by simpa using hB 0 {} (by simp)
  refine Exists.intro (Real.exp (K * B)) (And.intro (Real.one_le_exp (mul_nonneg hK hB')) ?_)
  intro X hX
  cases hD e he with | intro C hC =>
  cases hC.2 X hX with | intro G hG =>
  let S := G.filter fun d => d IN D /\ 1 < d /\ d <= X
  have hS (d : Real) (hd : d IN S) := (mem_filter.mp hd).2
  have hfac (d : Real) (hd : d IN S) : 1 < d /\ 1 / (1 - d ^ (-e)) <= K := by
    have hd' := hS d hd
    refine And.intro hd'.2.1 (one_div_le_one_div_of_le hb' (sub_le_sub_left ?_ _))
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hb.1)
      (hb.2 d hd'.1 hd'.2.1) (neg_nonpos.mpr he.le)
  cases finite_products he X S hfac with | intro F hF =>
  refine Exists.intro (F.filter fun y => y <= X) (And.intro ?_ ?_)
  next =>
    cases pow_unbounded_of_one_lt X (by norm_num : (1 : Real) < 2) with | intro n hn =>
    refine (count_by_weight he hX F hF.1).trans
      (mul_le_mul_of_nonneg_right (hF.2.1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hB n S ?_) hK))) (Real.rpow_nonneg (zero_le_one.trans hX) _))
    intro d hd
    have hd' := hS d hd
    exact And.intro hd'.1 (And.intro hd'.2.1 (hd'.2.2.trans hn.le))
  intro x hx hxX
  refine mem_filter.mpr (And.intro (hF.2.2 x (restrict_generators h1 ?_ hx hxX) hxX) hxX)
  intro d hd hd' hdX
  exact mem_filter.mpr (And.intro (hG.2 d hd hdX) (And.intro hd (And.intro hd' hdX)))

end Obstructions
