import Eight.Young91Moment
import Mathlib.Data.Nat.GCD.BigOperators

/- Higher moments for the centered functions of Young 2612.10047,
   Lemma 9.1. In a product with a prime occurring once, keep all the
   other factors fixed while averaging the factor for that prime. -/
open Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes.Moment
open Removal

variable {k n q : Nat} {E : Finset Nat} {f : Nat -> Nat -> Real}

theorem singleton_of_card (a : Fin (2*k) -> Nat) (many : k < (univ.image a).card) :
    Exists fun i => forall j, Ne j i -> Ne (a i) (a j) := by
  by_contra missing
  have two (b : Nat) (hb : Membership.mem (univ.image a) b) :
      2 <= (univ.filter fun i => a i = b).card := by
    refine (mem_image.mp hb).elim fun i hi => ?_
    rw [<- hi.2]
    by_contra! few
    apply missing
    refine Exists.intro i fun j ne eq => ne ?_
    exact card_le_one.mp (by omega : (univ.filter fun j => a j = a i).card <= 1)
      j (mem_filter.mpr (And.intro (mem_univ _) eq.symm))
      i (mem_filter.mpr (And.intro (mem_univ _) rfl))
  have count := sum_le_sum two
  rw [<- card_eq_sum_card_image, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at count
  omega

/-- Encode a tuple using at most k distinct values by a table of k
    entries in E and a map from positions to table indices. -/
theorem few_values (E : Finset Nat) (kp : 0 < k) :
    ((Fintype.piFinset fun _ : Fin (2*k) => E).filter fun a =>
      (univ.image a).card <= k).card <= E.card^k * k^(2*k) := by
  let tables := Fintype.piFinset fun _ : Fin k => E
  let indices := (univ : Finset (Fin (2*k) -> Fin k))
  let decode := fun p : Prod (Fin k -> Nat) (Fin (2*k) -> Fin k) => fun i => p.1 (p.2 i)
  have card : (SProd.sprod tables indices).card = E.card^k * k^(2*k) := by
    rw [card_product, Fintype.card_piFinset_const, card_univ, Fintype.card_pi_const,
      Fintype.card_fin]
  rw [<- card]
  apply card_le_card_of_surjOn decode
  intro a ha
  have mem := Fintype.mem_piFinset.mp (mem_filter.mp ha).1
  let S := univ.image a
  have sub (x : S) : Membership.mem E x.val := by
    refine (mem_image.mp x.property).elim fun i hi => ?_
    rw [<- hi.2]
    exact mem i
  let valAt := fun i => (Subtype.mk (a i) (mem_image_of_mem a (mem_univ i)) : S)
  let _ : Nonempty S := Nonempty.intro (valAt (Fin.mk 0 (by omega)))
  have bound : Fintype.card S <= Fintype.card (Fin k) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (mem_filter.mp ha).2
  refine (Function.Embedding.nonempty_of_card_le bound).elim fun code => ?_
  let table := fun j => (Function.invFun code j).val
  refine Exists.intro (table, fun i => code (valAt i)) (And.intro ?_ ?_)
  . exact mem_product.mpr (And.intro (Fintype.mem_piFinset.mpr fun j => sub _) (mem_univ _))
  . funext i
    change (Function.invFun code (code (valAt i))).val = a i
    rw [Function.leftInverse_invFun code.injective]

theorem sum_chunks (g : Nat -> Real) (n d : Nat) :
    (range (n*d)).sum g =
      (range n).sum (fun i => (range d).sum fun j => g (i*d+j)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Only the last incomplete period can contribute. -/
theorem incomplete (g : Nat -> Real) (B d a : Nat) {M : Real}
    (dp : 0 < d) (ap : 0 < a) (mp : 0 <= M) (bound : forall t, g t <= M)
    (cancel : forall t, (range a).sum (fun j => g (t+d*j)) = 0) :
    (range B).sum g <= M * (a*d : Nat) := by
  have period (t : Nat) : (range (a*d)).sum (fun j => g (t+j)) = 0 := by
    rw [sum_chunks, sum_comm]
    apply sum_eq_zero
    intro i _
    rw [<- cancel (t+i)]
    exact sum_congr rfl fun j _ => congrArg g (by ring)
  have full (n : Nat) : (range (n*(a*d))).sum g = 0 := by
    rw [sum_chunks]
    exact sum_eq_zero fun _ _ => period _
  have splitB : B / (a*d) * (a*d) + B % (a*d) = B := by
    rw [mul_comm (B / _), Nat.div_add_mod]
  conv_lhs => rw [<- splitB]
  rw [sum_range_add, full, zero_add]
  apply (sum_le_card_nsmul _ _ M fun _ _ => bound _).trans
  rw [card_range, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.mod_lt _ (by positivity : 0 < a*d)).le) mp

theorem term_le (h : Centered q E f) (a : Fin n -> Nat)
    (mem : forall i, Membership.mem E (a i)) (t : Nat) :
    univ.prod (fun i => f (a i) t) <= 2^n := by
  apply (le_abs_self _).trans
  rw [abs_prod]
  calc
    _ <= univ.prod (fun _ : Fin n => (2 : Real)) := by
      gcongr with i
      exact h.bound _ (mem i) t
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem singleton_sum (h : Centered q E f) {R : Real}
    (upper : forall e, Membership.mem E e -> (e : Real) <= R)
    (B : Nat) (a : Fin n -> Nat) (mem : forall i, Membership.mem E (a i))
    (i : Fin n) (single : forall j, Ne j i -> Ne (a i) (a j)) :
    (range B).sum (fun t => univ.prod (fun j => f (a j) t)) <= 2^n * (q : Real) * R^n := by
  let J := univ.erase i
  let d := q * J.prod a
  have pr (j : Fin n) := h.prime _ (mem j)
  have dp : 0 < d := Nat.mul_pos h.qp (prod_pos fun j _ => (pr j).pos)
  have qd : Dvd.dvd q d := dvd_mul_right _ _
  have co : (a i).Coprime d := by
    apply (h.cop _ (mem i)).mul_right
    exact Nat.coprime_prod_right_iff.mpr fun j hj =>
      (Nat.coprime_primes (pr i) (pr j)).mpr (single j (mem_erase.mp hj).1)
  have cancel (t : Nat) : (range (a i)).sum (fun b =>
      univ.prod fun j => f (a j) (t+d*b)) = 0 := by
    have eq (b : Nat) : univ.prod (fun j => f (a j) (t+d*b)) =
        f (a i) (t+d*b) * J.prod (fun j => f (a j) t) := by
      rw [<- mul_prod_erase _ _ (mem_univ i)]
      apply congrArg (fun x => f (a i) (t+d*b) * x)
      exact prod_congr rfl fun j hj => h.shift _ (mem j) d qd
        (dvd_mul_of_dvd_right (dvd_prod_of_mem _ hj) _) t b
    simp only [eq, <- sum_mul, h.mean _ (mem i) d qd co, zero_mul]
  apply (incomplete _ B d (a i) dp (pr i).pos (by positivity) (term_le h a mem) cancel).trans
  have period : a i * d = q * univ.prod a := by
    unfold d J
    rw [mul_left_comm, mul_prod_erase _ _ (mem_univ i)]
  rw [period, Nat.cast_mul, Nat.cast_prod, <- mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ <= univ.prod (fun _ : Fin n => R) := by
      gcongr with j
      exact upper _ (mem j)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- The first term bounds the error from incomplete periods. The second
    bounds the contribution of tuples supported on at most k primes. -/
theorem centered_moment (kp : 0 < k) (h : Centered q E f) {R : Real}
    (upper : forall e, Membership.mem E e -> (e : Real) <= R) (B : Nat) :
    (range B).sum (fun t => (E.sum fun e => f e t)^(2*k)) <=
      (E.card : Real)^(2*k) * (2^(2*k) * (q : Real) * R^(2*k)) +
      ((E.card : Real)^k * (k : Real)^(2*k)) * (B * (2 : Real)^(2*k)) := by
  let A := Fintype.piFinset fun _ : Fin (2*k) => E
  let K := 2^(2*k) * (q : Real) * R^(2*k)
  let L := B * (2 : Real)^(2*k)
  have kn : 0 <= K := by
    unfold K
    rw [pow_mul R]
    positivity
  simp_rw [sum_pow']
  rw [sum_comm]
  calc
    _ <= A.sum (fun a => K + if (univ.image a).card <= k then L else 0) := by
      apply sum_le_sum
      intro a ha
      have mem := Fintype.mem_piFinset.mp ha
      split
      . refine le_trans ?_ (le_add_of_nonneg_left kn)
        simpa only [card_range, nsmul_eq_mul] using
          sum_le_card_nsmul (range B) _ _ (fun t _ => term_le h a mem t)
      next many =>
        rw [add_zero]
        exact (singleton_of_card a (lt_of_not_ge many)).elim fun i single =>
          singleton_sum h upper B a mem i single
    _ <= _ := by
      rw [sum_add_distrib, <- sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        show A.card = E.card^(2*k) from Fintype.card_piFinset_const _ _, Nat.cast_pow]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast few_values E kp

end Young.PrimeOrders.Primes.Moment
