import PrimeOrders.Primes.FillMass
import PrimeOrders.Primes.Upper

/- Reciprocal sums for the two tests. The first bound makes the cost
   of excluding primes at the second step summable. -/
open Filter Real Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem grid_sieve {q X : Nat} {d : Mode} (dv : Dvd.dvd 8 q) :
    SieveSet X (onGridFills d X q) := by
  intro p hp
  have mem := mem_filter.mp (mem_filter.mp hp).1
  exact And.intro mem.2.1 (And.intro (dvd_trans dv mem.2.2)
    ((Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp mem.1).2))

theorem exponential_upper {d : Mode} {T : Nat -> Finset Nat} {f : Real -> Real}
    (cost : BadCofactors d)
    (grid : forall X p, Membership.mem (T X) p -> Exists fun r => InScale d X p r)
    (sieve : forall X, SieveSet X (T X))
    (low : Filter.Eventually (fun X : Nat => 1 / log X^2 <= f X / log X) atTop)
    {K : Real} (kp : 0 < K)
    (bound : Filter.Eventually (fun X : Nat => exp (-massT (T X)) <= K*f X) atTop)
    (b : Nat) : BlockUpper (fun p => Not (succeeds b d T p)) f := by
  refine upper_sieve.elim fun C h => ?_
  have cp := h.1
  refine Exists.intro (C*K + 64000) (And.intro (by positivity) ?_)
  filter_upwards [block_charge cost, h.2, bound, low, log_large 1, eventually_ge_atTop b]
    with X pairs upper mass large big bx dx j hj
  have lp : 0 < log X := by linarith
  apply (pairs dx b j T bx hj (grid X)).trans
  have cost' : 1 / log X^3 <= f X / log X :=
    le_trans (one_div_le_one_div_of_le (by positivity) (by gcongr; decide)) large
  calc
    _ <= C*X/log X * (K*f X) + 64000*X * (f X / log X) := by
      rw [div_eq_mul_one_div (64000 * (X : Real))]
      exact add_le_add ((upper j hj _ (sieve X)).trans
        (mul_le_mul_of_nonneg_left mass (by positivity)))
        (mul_le_mul_of_nonneg_left cost' (by positivity))
    _ = _ := by ring

theorem initial_floor : Filter.Eventually (fun X : Nat =>
    1 / log X^2 <= initialRate X / log X) atTop := by
  filter_upwards [large_loglog 4, log_large 1] with X big one
  have lp : 0 < log X := by linarith
  have comp : 2*sqrt (log (log X)) <= log (log X) := by
    nlinarith [Real.sq_sqrt (show 0 <= log (log X) by linarith)]
  rw [show 1 / log X^2 = exp (-log (log X)) / log X by rw [exp_neg, exp_log lp]; ring]
  apply div_le_div_of_nonneg_right _ lp.le
  exact exp_le_exp.mpr (by linarith)

theorem first_mass : Filter.Eventually (fun X : Nat =>
    exp (-massT (firstFills X)) <= exp 50 * initialRate X) atTop := by
  filter_upwards [grid_mass .original, modulus_growth 100 (1/2) (by norm_num) (by norm_num),
    log_large 1, large_loglog 4] with X mass small one big
  rw [<- Real.sqrt_eq_rpow] at small
  let L := log (log X)
  have lp : 0 < log X := by linarith
  have square : sqrt L ^ 2 = L := Real.sq_sqrt (by unfold L; linarith)
  have root : sqrt L <= L := by unfold L at *; nlinarith
  have sm : (modulus X : Real) <= L := by linarith [show (0 : Real) <= modulus X by positivity]
  have dy := modulus_dyadic X
  have pos : 0 < modulus X := dy.elim fun k hk => by rw [hk]; positivity
  have pp : (0 : Real) < (modulus X).totient := by exact_mod_cast Nat.totient_pos.mpr pos
  have phi : ((modulus X).totient : Real) <= modulus X := by exact_mod_cast Nat.totient_le _
  have ph : 100*((modulus X).totient : Real) <= sqrt L := by linarith
  have m : 2*sqrt L <= mainMass .original X (modulus X) := by
    unfold mainMass
    rw [cutoff, log_exp, Real.log_rpow lp]
    field_simp
    have h := mul_le_mul_of_nonneg_right ph (Real.sqrt_nonneg L)
    unfold L at *
    nlinarith
  have bound := (mass _ dy sm).1
  rw [initialRate, <- exp_add, exp_le_exp]
  change -massT (onGridFills .original X (modulus X)) <= 50 + -2 * sqrt L
  linarith

theorem first_upper (cost : BadCofactors .original) (b : Nat) :
    BlockUpper (fun p => Not (originalTest b p)) initialRate :=
  exponential_upper cost (fun _ _ h => (mem_filter.mp h).2)
    (fun X => grid_sieve (modulus_eight X)) initial_floor (exp_pos _) first_mass b

theorem dyadic_eight : Dyadic 8 := Exists.intro 3 rfl

theorem second_mass (d : Mode) : Filter.Eventually (fun X : Nat =>
    exp (-1050) * rate d X <= exp (-massT (onGridFills d X 8)) /\
    exp (-massT (onGridFills d X 8)) <= exp 1050 * rate d X) atTop := by
  filter_upwards [grid_mass d, log_large 1, large_loglog 8] with X h one eight
  have lp : 0 < log X := by linarith
  have ll : 0 < log (log X) := by linarith
  have bounds := h 8 dyadic_eight (by norm_num; exact eight)
  have p : 0 < rate d X := by cases d <;> unfold rate <;> positivity
  have matchRate : -1000 <= log (rate d X) + mainMass d X 8 /\
      log (rate d X) + mainMass d X 8 <= 1000 := by
    unfold mainMass
    rw [show Nat.totient 8 = 4 by decide]
    push_cast
    cases d
    . rw [rate, cutoff, log_exp, Real.log_rpow lp, Real.log_rpow lp]
      constructor <;> linarith
    . rw [rate, cutoff, Real.log_rpow (by positivity), log_div ll.ne' lp.ne', log_pow]
      push_cast
      rw [log_mul (by norm_num) ll.ne']
      constructor <;> linarith [log_le_sub_one_of_pos (show (0 : Real) < 4000 by norm_num),
        log_nonneg (show (1 : Real) <= 4000 by norm_num)]
  have rep := (exp_log p).symm
  rw [rep, <- exp_add, <- exp_add, exp_le_exp, exp_le_exp]
  constructor <;> linarith

def missTerm (F : Nat -> Prop) (p : Nat) := if p.Prime /\ F p then 1 / (p : Real) else 0

theorem eligible_mass (cost : BadCofactors .original) (b : Nat) (d : Mode) :
    Exists fun K : Real => 0 < K /\ Filter.Eventually (fun X : Nat =>
      exp (-massT (eligibleFills b d X)) <= K*rate d X) atTop := by
  let F := fun p => Not (originalTest b p)
  let f := missTerm F
  have s : Summable f := summable_misses F (first_upper cost b)
  let B := tsum f
  refine Exists.intro (exp (2*B) * exp 1050) (And.intro (by positivity) ?_)
  filter_upwards [second_mass d] with X rates
  let T := onGridFills d X 8
  have diff : massT T <= massT (eligibleFills b d X) + 2*B := by
    have sum : T.sum f <= B := s.sum_le_tsum T (by
      intro p _
      unfold missTerm
      split <;> positivity)
    apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left sum
      (show (0 : Real) <= 2 by norm_num)) _)
    unfold massT eligibleFills
    rw [sum_filter, mul_sum, <- sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have pr := (grid_sieve (dvd_refl 8) p hp).1
    have p2 : (2 : Real) <= p := by exact_mod_cast pr.two_le
    have p1 : (0 : Real) < p-1 := by linarith
    have pp : (0 : Real) < p := by linarith
    by_cases test : originalTest b p
    . simp [missTerm, F, test]
    . simp only [missTerm, F, test, pr, not_false_eq_true, and_self, ite_true, ite_false, zero_add]
      field_simp
      linarith
  calc
    _ <= exp (2*B) * exp (-massT T) := by rw [<- exp_add, exp_le_exp]; linarith
    _ <= exp (2*B) * (exp 1050 * rate d X) := mul_le_mul_of_nonneg_left rates.2 (exp_pos _).le
    _ = _ := by ring

theorem tests_upper {d : Mode} (first : BadCofactors .original) (cost : BadCofactors d)
    (b : Nat) : BlockUpper (missed b d) (rate d) := by
  refine (eligible_mass first b d).elim fun K h => ?_
  apply exponential_upper cost _ _ _ h.1 h.2
  . exact fun _ _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  . exact fun _ p hp => grid_sieve (dvd_refl 8) p (mem_filter.mp hp).1
  . filter_upwards [log_large (exp 1)] with X big
    exact SumBlocks.density_ge d big

end Young.PrimeOrders.Primes
