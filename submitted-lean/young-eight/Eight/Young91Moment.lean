import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/- Young 2612.10047, Lemma 9.1. Only the three pairings can
   contribute a nonzero sum over a complete period. -/
open Finset
noncomputable section
namespace Young.PrimeOrders.Removal

private theorem chunks (f : Nat -> Real) (n d : Nat) :
    (range (n*d)).sum f =
      (range n).sum (fun k => (range d).sum fun i => f (k*d+i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem incomplete (f : Nat -> Real) (B d a : Nat)
    (dp : 0 < d) (ap : 0 < a) (small : forall t, f t <= 16)
    (zero : forall t, (range a).sum (fun k => f (t+d*k)) = 0) :
    (range B).sum f <= 16 * ((a : Real)*d) := by
  have complete (t : Nat) : (range (a*d)).sum (fun j => f (t+j)) = 0 := by
    rw [chunks, sum_comm]
    apply sum_eq_zero
    intro i _
    convert zero (t+i) using 1
    apply sum_congr rfl
    intro k _
    congr 1
    ring
  have full (n : Nat) : (range (n*(a*d))).sum f = 0 := by
    rw [chunks]
    exact sum_eq_zero (fun k _ => complete _)
  have decomp : B / (a*d) * (a*d) + B % (a*d) = B := by
    rw [mul_comm (B / _), Nat.div_add_mod]
  conv_lhs => rw [<- decomp]
  rw [sum_range_add, full, zero_add]
  refine (sum_le_card_nsmul _ _ 16 fun _ _ => small _).trans ?_
  rw [card_range, nsmul_eq_mul, mul_comm, <- Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.mod_lt _ (by positivity : 0 < a*d)).le) (by norm_num)

structure Centered (q : Nat) (E : Finset Nat) (f : Nat -> Nat -> Real) : Prop where
  qp : 0 < q
  prime : forall e, Membership.mem E e -> e.Prime
  cop : forall e, Membership.mem E e -> e.Coprime q
  bound : forall e, Membership.mem E e -> forall t, abs (f e t) <= 2
  shift : forall e, Membership.mem E e -> forall d, Dvd.dvd q d -> Dvd.dvd e d ->
    forall t k, f e (t+d*k) = f e t
  mean : forall e, Membership.mem E e -> forall d, Dvd.dvd q d -> e.Coprime d ->
    forall t, (range e).sum (fun k => f e (t+d*k)) = 0

variable {q B : Nat} {E : Finset Nat} {f : Nat -> Nat -> Real} {R : Real}
  {a b c d : Nat}

private theorem product_le (h : Centered q E f)
    (ha : Membership.mem E a) (hb : Membership.mem E b)
    (hc : Membership.mem E c) (hd : Membership.mem E d) (t : Nat) :
    f a t * f b t * f c t * f d t <= 16 := by
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul, abs_mul]
  have A := h.bound a ha t
  have C := h.bound c hc t
  have D := h.bound d hd t
  have H := h.bound b hb t
  calc
    _ <= (2 : Real)*2*2*2 := by gcongr
    _ = _ := by norm_num

private theorem singleton_le (h : Centered q E f)
    (upper : forall e, Membership.mem E e -> (e : Real) <= R)
    (ha : Membership.mem E a) (hb : Membership.mem E b)
    (hc : Membership.mem E c) (hd : Membership.mem E d)
    (ab : Ne a b) (ac : Ne a c) (ad : Ne a d) :
    (range B).sum (fun t => f a t * f b t * f c t * f d t) <= 16*q*R^4 := by
  let l := q*b*c*d
  have ap := h.prime a ha
  have bp := h.prime b hb
  have cp := h.prime c hc
  have dp := h.prime d hd
  have lp : 0 < l := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h.qp bp.pos) cp.pos) dp.pos
  have ql : Dvd.dvd q l := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have al : a.Coprime l := (((h.cop a ha).mul_right
    ((Nat.coprime_primes ap bp).mpr ab)).mul_right
      ((Nat.coprime_primes ap cp).mpr ac)).mul_right ((Nat.coprime_primes ap dp).mpr ad)
  have bl : Dvd.dvd b l := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have cl : Dvd.dvd c l := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dl : Dvd.dvd d l := dvd_mul_left _ _
  have zero (t : Nat) : (range a).sum (fun k =>
      f a (t+l*k) * f b (t+l*k) * f c (t+l*k) * f d (t+l*k)) = 0 := by
    simp only [h.shift b hb l ql bl, h.shift c hc l ql cl, h.shift d hd l ql dl,
      <- sum_mul, h.mean a ha l ql al, zero_mul]
  apply (incomplete _ B l a lp ap.pos (product_le h ha hb hc hd) zero).trans
  have r0 : 0 <= R := (Nat.cast_nonneg a).trans (upper a ha)
  unfold l
  push_cast
  calc
    _ <= 16*(R*((q : Real)*R*R*R)) := by
      gcongr <;> exact upper _ (by assumption)
    _ = _ := by ring

private def matchCost (B a b c d : Nat) : Real :=
  if d = a then (if c = b then 16*(B : Real) else 0) else 0

private theorem quad_le (h : Centered q E f)
    (upper : forall e, Membership.mem E e -> (e : Real) <= R)
    (ha : Membership.mem E a) (hb : Membership.mem E b)
    (hc : Membership.mem E c) (hd : Membership.mem E d) :
    (range B).sum (fun t => f a t * f b t * f c t * f d t) <=
      16*q*R^4 + matchCost B a b c d + matchCost B b a c d + matchCost B c a b d := by
  by_cases pairs : (d = a /\ c = b) \/ (d = b /\ c = a) \/ (d = c /\ b = a)
  . apply (sum_le_card_nsmul _ _ _ (fun t _ => product_le h ha hb hc hd t)).trans
    rw [card_range, nsmul_eq_mul, mul_comm]
    have nn : 0 <= 16*(q : Real)*R^4 := by positivity
    have bn : 0 <= 16*(B : Real) := by positivity
    unfold matchCost
    split_ifs <;> first | linarith only [nn, bn] | tauto
  have one : (Ne a b /\ Ne a c /\ Ne a d) \/ (Ne b a /\ Ne b c /\ Ne b d) \/
      (Ne c a /\ Ne c b /\ Ne c d) \/ (Ne d a /\ Ne d b /\ Ne d c) := by grind
  have cost (x y z : Nat) : 0 <= matchCost B x y z d := by
    unfold matchCost
    split_ifs <;> positivity
  apply le_trans (b := 16*(q : Real)*R^4)
  . rcases one with h1 | h1 | h1 | h1
    . exact singleton_le h upper ha hb hc hd h1.1 h1.2.1 h1.2.2
    . simp_rw [mul_comm (f a _) (f b _)]
      exact singleton_le h upper hb ha hc hd h1.1 h1.2.1 h1.2.2
    . apply le_trans _ (singleton_le (B := B) h upper hc ha hb hd h1.1 h1.2.1 h1.2.2)
      exact le_of_eq (sum_congr rfl (fun t _ => by ring))
    . apply le_trans _ (singleton_le (B := B) h upper hd ha hb hc h1.1 h1.2.1 h1.2.2)
      exact le_of_eq (sum_congr rfl (fun t _ => by ring))
  . linarith only [cost a b c, cost b a c, cost c a b]

private theorem fourth_expand (E : Finset Nat) (f : Nat -> Real) :
    (E.sum f)^4 = E.sum (fun a => E.sum fun b => E.sum fun c => E.sum fun d =>
      f a * f b * f c * f d) := by
  rw [show (E.sum f)^4 = E.sum f * E.sum f * E.sum f * E.sum f by ring]
  simp only [sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem total_cost (E : Finset Nat) (B : Nat) (K : Real) :
    E.sum (fun a => E.sum fun b => E.sum fun c => E.sum fun d =>
      K + matchCost B a b c d + matchCost B b a c d + matchCost B c a b d) =
      K * E.card^4 + 48*B*(E.card : Real)^2 := by
  have inner (a b : Nat) (ha : Membership.mem E a) (hb : Membership.mem E b) :
      E.sum (fun c => E.sum fun d =>
        K + matchCost B a b c d + matchCost B b a c d + matchCost B c a b d) =
      K * E.card^2 + 32*B + (if b = a then 16*B*(E.card : Real) else 0) := by
    calc
      _ = E.sum (fun c => E.card*K + (if c = b then 16*(B : Real) else 0) +
          (if c = a then 16*(B : Real) else 0) + (if b = a then 16*(B : Real) else 0)) := by
        apply sum_congr rfl
        intro c hc
        simp [matchCost, sum_add_distrib, ha, hb, hc]
      _ = _ := by
        simp [sum_add_distrib, ha, hb]
        split <;> ring
  calc
    _ = E.sum (fun _ => (E.card : Real)*(K*E.card^2+32*B) + 16*B*E.card) := by
      apply sum_congr rfl
      intro a ha
      calc
        _ = E.sum (fun b => K*E.card^2+32*B +
            (if b = a then 16*B*(E.card : Real) else 0)) :=
          sum_congr rfl fun b hb => inner a b ha hb
        _ = _ := by simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ha,
          ite_true]; ring
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem fourth_moment (h : Centered q E f)
    (upper : forall e, Membership.mem E e -> (e : Real) <= R) (B : Nat) :
    (range B).sum (fun t => (E.sum fun e => f e t)^4) <=
      16*q*R^4 * E.card^4 + 48*B*(E.card : Real)^2 := by
  simp_rw [fourth_expand]
  rw [<- total_cost, sum_comm]
  apply sum_le_sum
  intro a ha
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  rw [sum_comm]
  apply sum_le_sum
  intro c hc
  rw [sum_comm]
  exact sum_le_sum fun d hd => quad_le h upper ha hb hc hd

end Young.PrimeOrders.Removal
