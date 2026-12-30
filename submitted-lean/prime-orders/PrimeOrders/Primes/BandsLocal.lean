import PrimeOrders.Primes.Counting

/- The finite Bonferroni inequalities for one band in (11) of the
   primes paper. One evaluation gives the divisibility
   indicators and another gives their independent model. -/
open Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes.Bands

abbrev Family := Finset (Finset Nat)

def unitWeights (P : Finset Nat) (x : Nat -> Real) : Prop :=
  forall p, Membership.mem P p -> 0 <= x p /\ x p <= 1

def survive (P : Finset Nat) (x : Nat -> Real) : Real :=
  P.prod fun p => 1 - x p

def poly (U : Family) (x : Nat -> Real) : Real :=
  U.sum fun S => S.prod fun p => -x p

def trunc (P : Finset Nat) (k : Nat) : Family :=
  P.powerset.filter fun S => S.card <= k

def layer (P : Finset Nat) (k : Nat) (x : Nat -> Real) : Real :=
  (powersetCard k P).sum fun S => S.prod x

variable {P : Finset Nat} {x : Nat -> Real}

theorem survive_nonneg (h : unitWeights P x) : 0 <= survive P x :=
  prod_nonneg fun p hp => sub_nonneg.mpr (h p hp).2

theorem survive_lower (h : unitWeights P x) : 1 - P.sum x <= survive P x := by
  induction P using Finset.induction_on with
  | empty => simp [survive]
  | @insert p P hp ih =>
    have hp' := h p (mem_insert_self _ _)
    have hP : unitWeights P x := fun q hq => h q (mem_insert_of_mem hq)
    have pos := sum_nonneg (s := P) (f := x) fun q hq => (hP q hq).1
    unfold survive
    rw [sum_insert hp, prod_insert hp]
    exact le_trans (by nlinarith [mul_nonneg hp'.1 pos])
      (mul_le_mul_of_nonneg_left (ih hP) (sub_nonneg.mpr hp'.2))

theorem layer_nonneg (h : unitWeights P x) (k : Nat) : 0 <= layer P k x :=
  sum_nonneg fun _ hS => prod_nonneg fun p hp =>
    (h p ((mem_powersetCard.mp hS).1 hp)).1

private theorem layer_insert {p : Nat} (hp : Not (Membership.mem P p)) (k : Nat) :
    layer (insert p P) (k+1) x = layer P (k+1) x + x p * layer P k x := by
  unfold layer
  simp only [powersetCard_eq_filter, sum_filter]
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hS
  have np := notMem_mono (mem_powerset.mp hS) hp
  simp only [prod_insert np, card_insert_of_notMem np, Nat.add_right_cancel_iff, mul_ite, mul_zero]

/-- A geometric estimate suffices for the loss in (11). -/
theorem layer_upper (h : unitWeights P x) (k : Nat) :
    layer P k x <= P.sum x ^ k := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [layer]
    | succ k => simp [layer, powersetCard_eq_empty.mpr (show ({} : Finset Nat).card < k+1 by simp)]
  | @insert p P hp ih =>
    cases k with
    | zero => simp [layer]
    | succ k =>
      have hp' := (h p (mem_insert_self _ _)).1
      have hP : unitWeights P x := fun q hq => h q (mem_insert_of_mem hq)
      have pos := sum_nonneg (s := P) (f := x) fun q hq => (hP q hq).1
      rw [layer_insert hp, sum_insert hp]
      calc
        _ <= P.sum x ^ (k+1) + x p * P.sum x ^ k :=
          add_le_add (ih hP (k+1)) (mul_le_mul_of_nonneg_left (ih hP k) hp')
        _ = (x p + P.sum x) * P.sum x ^ k := by ring
        _ <= (x p + P.sum x) * (x p + P.sum x) ^ k :=
          mul_le_mul_of_nonneg_left
            (by gcongr; exact le_add_of_nonneg_left hp') (by positivity)
        _ = _ := (pow_succ' _ _).symm

theorem poly_layer (P : Finset Nat) (k : Nat) (x : Nat -> Real) :
    poly (powersetCard k P) x = (-1)^k * layer P k x := by
  unfold poly layer
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [prod_neg, (mem_powersetCard.mp hS).2]

theorem trunc_disjoint (P : Finset Nat) (k : Nat) :
    Disjoint (trunc P k) (powersetCard (k+1) P) := by
  apply disjoint_left.mpr
  intro S hS hS'
  have := (mem_filter.mp hS).2
  have := (mem_powersetCard.mp hS').2
  omega

theorem trunc_succ (P : Finset Nat) (k : Nat) :
    trunc P (k+1) = Max.max (trunc P k) (powersetCard (k+1) P) := by
  ext S
  simp only [trunc, mem_filter, mem_powerset, mem_union, mem_powersetCard]
  rw [<- and_or_left]
  exact and_congr_right fun _ => by omega

/-- On inserting p the truncation gains an error of known sign
    from subsets of size exactly k. -/
private theorem poly_insert {p : Nat} (hp : Not (Membership.mem P p)) (k : Nat) :
    poly (trunc (insert p P) k) x =
      (1 - x p) * poly (trunc P k) x + x p * ((-1)^k * layer P k x) := by
  rw [<- poly_layer, show forall a b : Real,
      (1-x p)*a + x p*b = a + x p*(b-a) from fun a b => by ring]
  unfold poly trunc
  simp only [powersetCard_eq_filter, sum_filter]
  rw [sum_powerset_insert hp, <- sum_sub_distrib, mul_sum]
  apply congrArg
  apply sum_congr rfl
  intro S hS
  have np := notMem_mono (mem_powerset.mp hS) hp
  rw [prod_insert np, card_insert_of_notMem np]
  split_ifs <;> first | omega | ring

private theorem signed_bound (h : unitWeights P x) (k : Nat) :
    0 <= (-1 : Real)^k * (poly (trunc P k) x - survive P x) := by
  induction P using Finset.induction_on with
  | empty => simp [poly, trunc, survive, filter_singleton]
  | @insert p P hp ih =>
    have hp' := h p (mem_insert_self _ _)
    have hP : unitWeights P x := fun q hq => h q (mem_insert_of_mem hq)
    have eq : survive (insert p P) x = (1-x p) * survive P x := prod_insert hp
    rw [poly_insert hp, eq]
    have sign : ((-1 : Real)^k)^2 = 1 := by rw [<- pow_mul, mul_comm, pow_mul]; norm_num
    calc
      _ <= (1 - x p) * ((-1)^k * (poly (trunc P k) x - survive P x)) +
          x p * layer P k x :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hp'.2) (ih hP))
          (mul_nonneg hp'.1 (layer_nonneg hP k))
      _ = _ := by linear_combination -x p * layer P k x * sign

theorem bonferroni (h : unitWeights P x) (k : Nat) (hk : Even k) :
    poly (trunc P k) x + poly (powersetCard (k+1) P) x <= survive P x /\
    survive P x <= poly (trunc P k) x := by
  have high := signed_bound h k
  have low := signed_bound h (k+1)
  rw [hk.neg_one_pow, one_mul] at high
  rw [pow_succ, hk.neg_one_pow, one_mul, trunc_succ, poly, sum_union (trunc_disjoint P k)] at low
  exact And.intro (by unfold poly; linarith only [low]) (sub_nonneg.mp high)

end Young.PrimeOrders.Primes.Bands
