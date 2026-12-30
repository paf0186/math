import Package.Count
import Package.Screen
import Young.SieveTruncate

open Filter Finset Real
open scoped Classical
noncomputable section

namespace Young.SignedOrders
open PrimeOrders PrimeOrders.Primes

private def reciprocalError (p : Nat) : Real := 2 * (1 / (p : Real)^2)

private theorem eulerProduct_lower {X : Nat} {T : Finset Nat} (ht : SieveSet X T) :
    exp (massT T - tsum reciprocalError) <= T.prod (fun p => 1 + 1 / ((p : Real)-1)) := by
  have hsum : Summable reciprocalError :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2
  have herr := hsum.sum_le_tsum T (fun p _ => show 0 <= reciprocalError p by
    unfold reciprocalError; positivity)
  have local_bound (p : Nat) (hp : Membership.mem T p) :
      1 / ((p : Real)-1) - reciprocalError p <= log (1 + 1 / ((p : Real)-1)) := by
    have two : (2 : Real) <= p := by exact_mod_cast (ht p hp).1.two_le
    have pos : (0 : Real) < p := by linarith
    have sub : (0 : Real) < (p : Real)-1 := by linarith
    have h := log_le_sub_one_of_pos (div_pos sub pos)
    rw [log_div sub.ne' pos.ne'] at h
    have logBound : 1 / (p : Real) <= log (1 + 1 / ((p : Real)-1)) := by
      rw [show 1 + 1 / ((p : Real)-1) = p / ((p : Real)-1) by
        field_simp; ring, log_div pos.ne' sub.ne']
      rw [show ((p : Real)-1)/p - 1 = -(1/p) by field_simp; ring] at h
      linarith
    apply le_trans _ logBound
    unfold reciprocalError
    field_simp
    nlinarith
  have local_pos (p : Nat) (hp : Membership.mem T p) :
      0 < 1 + 1 / ((p : Real)-1) := by
    have two : (2 : Real) <= p := by exact_mod_cast (ht p hp).1.two_le
    have sub : 0 < (p : Real)-1 := by linarith
    positivity
  have sumBound := sum_le_sum local_bound
  rw [sum_sub_distrib, <- massT, <- log_prod (fun p hp => (local_pos p hp).ne')] at sumBound
  rw [<- exp_log (prod_pos local_pos), exp_le_exp]
  linarith

/- For Farrell 2612.09452, Theorem 2.5, use level n^5 with
   n = floor (X^(1/10)). At most half the Euler product weight
   is lost at this level, since the mean log of the modulus is
   at most 2 log n by Farrell 2612.09452, Theorem 3.4. -/
private theorem integer_avoidance_rate {X : Nat} {T : Finset Nat}
    (hn : 5 <= Upper.limit X) (ht : SieveSet X T) :
    ((avoids (Ico X (2*X)) T).card : Real) <=
      (144 * exp (tsum reciprocalError))*X*exp (-massT T) := by
  let n := Upper.limit X
  let Q := n^5
  let w := fun p : Nat => if Membership.mem T p then 1 else 0
  let D := T.powerset.filter fun S => S.sum (fun p => log p) <= 5*log n
  let H := ((Icc 1 Q).filter Squarefree).sum (Sieve2.hfac w)
  let A : Real := (avoids (Ico X (2*X)) T).card
  have np : (1 : Real) < n := by exact_mod_cast (show 1 < n by omega)
  have logn := log_pos np
  have primes (p : Nat) (hp : Membership.mem T p) : Membership.mem (Nat.primesLE n) p :=
    (mem_filter.mp (Upper.contains ht p hp)).1
  have large (p : Nat) (hp : Membership.mem T p) : 3 <= p := by
    have h := (mem_filter.mp (Upper.contains ht p hp)).2
    omega
  have mean : (T.sum fun p => log p / p) <= 2*log n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg primes ?_)
      (Young.Sieve.sum_log_div_primesLE_le n (by omega))
    intro p _ _
    exact div_nonneg (log_natCast_nonneg p) (by positivity)
  have truncate : (T.prod fun p => 1 + 1 / ((p : Real)-1)) / 2 <= D.sum (Young.Sieve.W 1) := by
    simpa only [Nat.cast_one, one_mul] using
      Young.Sieve.half_prod_le_sum_W large (le_refl 1) (by decide : 1 <= 2)
        (show 0 < 5*log n by positivity)
        (show (T.sum fun p => (1 : Real)*log p/p) <= (5*log n)/2 by
          simp only [one_mul]; linarith)
  have factors (S : Finset Nat) (hS : Membership.mem D S) : (S.prod id).primeFactors = S :=
    Nat.primeFactors_prod fun p hp => (ht p (mem_powerset.mp (mem_filter.mp hS).1 hp)).1
  have trunc_le : D.sum (Young.Sieve.W 1) <= H := by
    refine sum_le_sum_of_injOn (fun S : Finset Nat => S.prod id) ?_ ?_ ?_ ?_
    . intro S hS U hU eq
      exact (factors S hS).symm.trans ((congrArg Nat.primeFactors eq).trans (factors U hU))
    . apply image_subset_iff.mpr
      intro S hS
      have sq := Nat.squarefree_prod_primeFactors (S.prod id)
      rw [factors S hS] at sq
      have size : S.prod id <= Q := by
        have lim := (mem_filter.mp hS).2
        have lp (p : Nat) (hp : Membership.mem S p) : Ne (p : Real) 0 := by
          exact_mod_cast (ht p (mem_powerset.mp (mem_filter.mp hS).1 hp)).1.ne_zero
        rw [<- log_prod lp, show 5 * log n = log ((n : Real)^5) by simp [log_pow]] at lim
        have le := (Real.log_le_log_iff (prod_pos fun p hp =>
          by exact_mod_cast (ht p (mem_powerset.mp (mem_filter.mp hS).1 hp)).1.pos)
          (by positivity)).mp lim
        rw [<- Nat.cast_prod] at le
        exact_mod_cast le
      exact mem_filter.mpr (And.intro (mem_Icc.mpr
        (And.intro (Nat.one_le_iff_ne_zero.mpr sq.ne_zero) size)) sq)
    . intro S hS
      apply le_of_eq
      rw [Sieve2.hfac, factors S hS, Young.Sieve.W]
      refine prod_congr rfl fun p hp => ?_
      simp [w, mem_powerset.mp (mem_filter.mp hS).1 hp]
    . intro q _ _
      exact prod_nonneg fun p hp => by
        have pr := Nat.prime_of_mem_primeFactors hp
        by_cases pw : Membership.mem T p
        . simpa [w, pw] using Young.Sieve.weight_nonneg (show 1 < p by exact pr.two_le)
        . simp [w, pw]
  have lower : exp (massT T - tsum reciprocalError)/2 <= H :=
    (div_le_div_of_nonneg_right (eulerProduct_lower ht) (by norm_num)).trans
      (truncate.trans trunc_le)
  have size : (Q : Real)^2 <= X := by
    rw [show (Q : Real) = (n : Real)^5 by simp [Q], <- pow_mul]
    exact_mod_cast Upper.limit_pow X
  have xp : 0 < X := by
    have hnX := Upper.limit_pow X
    exact (pow_pos (show 0 < n by omega) 10).trans_le hnX
  have sieve : A * H <= 72 * (X : Real) :=
    (integer_sieve (T := T) xp (show 0 < Q by positivity)).trans (by linarith)
  have cost := (mul_le_mul_of_nonneg_left lower (show 0 <= A by positivity)).trans sieve
  have bound : A <= 144 * (X : Real) / exp (massT T - tsum reciprocalError) := by
    field_simp
    linarith only [cost]
  apply bound.trans
  rw [div_eq_mul_inv, <- exp_neg, show -(massT T - tsum reciprocalError) =
    tsum reciprocalError + -massT T by ring, exp_add]
  exact le_of_eq (by ring)

private theorem factorRate_lower {x : Real} (hx : exp 1 <= log x) :
    1 / log x <= factorRate x := by
  have lp : 0 < log x := (exp_pos _).trans_le hx
  have hl : 1 <= log x := (one_le_exp (by norm_num : (0 : Real) <= 1)).trans hx
  have ll : 1 <= log (log x) := by simpa using log_le_log (exp_pos _) hx
  have bound : 1 / log x <= 1 := by
    exact (div_le_one lp).mpr hl
  calc
    _ = (1 / log x) ^ (1 : Real) := (Real.rpow_one _).symm
    _ <= (1 / log x) ^ (3/16 : Real) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) bound (by norm_num)
    _ <= _ := Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right ll lp.le) (by norm_num)

private theorem factorRate_compare {X x : Real} (large : exp 1 <= log X)
    (pos : 0 < X) (le : X <= x) (scale : log x <= 4*log X) :
    factorRate X <= 4*factorRate x := by
  have logs := log_le_log pos le
  have lp := (exp_pos 1).trans_le large
  have lpx := lp.trans_le logs
  have ll : 0 <= log (log X) := log_nonneg
    ((one_le_exp (by norm_num : (0 : Real) <= 1)).trans large)
  have llx := ll.trans (log_le_log lp logs)
  have base : log (log X) / log X <= 4*(log (log x) / log x) := by
    apply (div_le_div_of_nonneg_right (log_le_log lp logs) lp.le).trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left scale llx]
  unfold factorRate
  apply (Real.rpow_le_rpow (by positivity) base (by norm_num)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have four := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : Real) <= 4)
    (by norm_num : (3/16 : Real) <= 1)
  rw [Real.rpow_one] at four
  exact mul_le_mul_of_nonneg_right four (by positivity)

private theorem odd_block_rate (cost : BadCofactors .extended) (b : Nat)
    (mass : forall i : Fin 32, RateMass b i) :
    Exists fun C : Real => 0 < C /\ Filter.Eventually (fun X : Nat => Dyadic X ->
      ((oddBlockMisses b X).card : Real) <= C*X*factorRate X) atTop := by
  choose K hK using mass
  let A := 144 * exp (tsum reciprocalError)
  let C := fun i : Fin 32 => A*K i + 64000
  have Cp (i : Fin 32) : 0 < C i := by
    unfold C A
    have := (hK i).1
    positivity
  have uniform : Filter.Eventually (fun X : Nat => forall i : Fin 32,
      exp (-massT (rateFills b i X)) <= K i * factorRate X) atTop :=
    Filter.eventually_all.mpr fun i => (hK i).2
  refine Exists.intro (univ.sum C) (And.intro ?_ ?_)
  . exact sum_pos (fun i _ => Cp i) univ_nonempty
  have power := (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1/10)).comp
    (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [integer_charge cost, uniform, log_large (exp 1),
    power.eventually_ge_atTop 5, eventually_ge_atTop b] with X charge hmass hl big bx dx
  have lp : 0 < log X := (exp_pos _).trans_le hl
  have one : 1 <= log X := (one_le_exp (by norm_num : (0 : Real) <= 1)).trans hl
  have hn : 5 <= Upper.limit X := Nat.le_floor (by exact_mod_cast
    (show (5 : Real) <= (X : Real)^(1/10 : Real) from big))
  have repay : 1 / log X^3 <= factorRate X := by
    apply le_trans _ (factorRate_lower hl)
    apply one_div_le_one_div_of_le lp
    simpa only [pow_one] using (show log X^1 <= log X^3 by gcongr; decide)
  let F := fun i : Fin 32 =>
    (Ico X (2*X)).filter fun m => Not (PrimeOrders.Primes.hits .extended X m (rateFills b i X))
  have each (i : Fin 32) : ((F i).card : Real) <= C i * X * factorRate X := by
    have span (p : Nat) (hp : Membership.mem (rateFills b i X) p) :
        Exists fun r => InScale .extended X p r := (mem_filter.mp (rateFills_onGrid hp)).2
    have sieve : SieveSet X (rateFills b i X) :=
      fun p hp => grid_sieve (dvd_refl 8) p (rateFills_onGrid hp)
    apply (charge dx _ span).trans
    calc
      _ <= (A*X)*(K i*factorRate X) + 64000*X*factorRate X := by
        apply add_le_add
        . exact (integer_avoidance_rate hn sieve).trans
            (mul_le_mul_of_nonneg_left (hmass i) (by positivity))
        . rw [div_eq_mul_one_div (64000*(X : Real))]
          exact mul_le_mul_of_nonneg_left repay (by positivity)
      _ = _ := by unfold C; ring
  have cover : oddBlockMisses b X <= univ.biUnion F := by
    intro m hm
    have mem := mem_filter.mp hm
    have loc := mem_Ico.mp mem.1
    have fail : Not (forall i : Fin 32, PrimeOrders.Primes.hits .extended X m (rateFills b i X)) :=
      fun hits => mem.2.2 (of_class_hits mem.2.1 fun i =>
        Exists.intro X (And.intro dx (And.intro bx (And.intro loc.1 (And.intro loc.2 (hits i))))))
    obtain missing := not_forall.mp fail
    exact missing.elim fun i hi => mem_biUnion.mpr
      (Exists.intro i (And.intro (mem_univ i) (mem_filter.mpr (And.intro mem.1 hi))))
  calc
    _ <= univ.sum (fun i => ((F i).card : Real)) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ <= univ.sum (fun i => C i * X * factorRate X) := sum_le_sum fun i _ => each i
    _ = _ := by rw [sum_mul, sum_mul]

/-- Under (G), a reciprocal mass estimate for each filter bounds the
number of missed odd integers up to x by a constant times x * factorRate x. -/
theorem integerRate (g : G) (b : Nat) (mass : forall i : Fin 32, RateMass b i) :
    RateOdd (Hit b) := by
  have extended := bad_cofactors (Or.inr rfl)
    (full_to_grid (full_si g) .extended) grid_of_integral few_cofactors
  refine (odd_block_rate extended b mass).elim fun C hC => ?_
  refine (eventually_atTop.mp hC.2).elim fun N hN => ?_
  have cp := hC.1
  refine Exists.intro (2 + 8*C) (And.intro (by positivity) ?_)
  have cast := tendsto_natCast_atTop_atTop (R := Real)
  have quarter := SumBlocks.quarter_large.comp cast
  filter_upwards [eventually_ge_atTop (1 : Nat), quarter.eventually_ge_atTop (N : Real),
    (tendsto_log_atTop.comp quarter).eventually_ge_atTop (exp 1),
    log_large (exp 1),
    cast.eventually (PrimesReview.log_pow_le_rpow 1 1
      (by norm_num : (0 : Real) < 1/4))] with x x1 big lq lx save
  let y := SumBlocks.quarter x
  have xp : (0 : Real) < x := by exact_mod_cast (show 0 < x by omega)
  have yp : 0 < y := SumBlocks.quarter_pos xp
  have fx : 0 <= factorRate x := (by positivity : (0 : Real) <= 1 / log x).trans
    (factorRate_lower lx)
  let S := (Icc 1 x).filter fun m => Odd m /\ Not (Hit b m)
  let J := (range (x+1)).filter fun k => y <= (2 : Real)^k /\ (2 : Nat)^k <= x
  have cover : S <= max (Icc 1 (2 * Nat.floor y)) (J.biUnion fun k => oddBlockMisses b (2^k)) := by
    intro m hm
    have mem := mem_filter.mp hm
    have loc := mem_Icc.mp mem.1
    refine (SumBlocks.dyadic_index (show 0 < m by omega)).elim fun k hk => ?_
    by_cases small : (2 : Real)^k < y
    . have l : (2 : Nat)^k <= Nat.floor y := Nat.le_floor (by exact_mod_cast small.le)
      exact mem_union.mpr (Or.inl (mem_Icc.mpr (And.intro loc.1 (by omega))))
    . have kJ : Membership.mem J k := mem_filter.mpr (And.intro (mem_range.mpr (by omega))
        (And.intro (le_of_not_gt small) (hk.2.1.trans loc.2)))
      have missed : Membership.mem (oddBlockMisses b (2^k)) m :=
        mem_filter.mpr (And.intro (mem_Ico.mpr hk.2) mem.2)
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr (Exists.intro k (And.intro kJ missed))))
  have total : (S.card : Real) <= ((Icc 1 (2 * Nat.floor y)).card : Real) +
      J.sum (fun k => ((oddBlockMisses b (2^k)).card : Real)) := by
    exact_mod_cast (card_le_card cover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have initial : ((Icc 1 (2 * Nat.floor y)).card : Real) <= 2*x*factorRate x := by
    have logy : log x <= y := by simpa [y, SumBlocks.quarter] using save
    have inv : 1 <= y*factorRate x := by
      have lp : 0 < log x := (exp_pos _).trans_le lx
      calc
        _ = log x * (1 / log x) := by field_simp
        _ <= _ := mul_le_mul logy (factorRate_lower lx) (by positivity) yp.le
    have ysq : y*y <= x := by
      rw [show y*y = sqrt x from SumBlocks.quarter_sq xp, sqrt_eq_rpow]
      calc
        _ <= (x : Real) ^ (1 : Real) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast x1) (by norm_num)
        _ = _ := Real.rpow_one _
    calc
      _ = 2 * (Nat.floor y : Real) := by
        simp only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
      _ <= 2*y := mul_le_mul_of_nonneg_left (Nat.floor_le yp.le) (by norm_num)
      _ <= 2*y*(y*factorRate x) := le_mul_of_one_le_right (by positivity) inv
      _ = 2*(y*y)*factorRate x := by ring
      _ <= _ := mul_le_mul_of_nonneg_right (by linarith) fx
  have tail : (J.sum (fun k => ((oddBlockMisses b (2^k)).card : Real))) <=
      8*C*x*factorRate x := by
    calc
      _ <= J.sum (fun k => (4*C)*(2 : Real)^k*factorRate x) := by
        apply sum_le_sum
        intro k hk
        let X : Nat := 2^k
        have lo : y <= X := by exact_mod_cast (mem_filter.mp hk).2.1
        have hi := (mem_filter.mp hk).2.2
        have bigX : N <= X := by exact_mod_cast (big.trans lo)
        have hl : exp 1 <= log X := lq.trans (log_le_log yp lo)
        have scale : log x <= 4*log X := by
          have l := log_le_log yp lo
          change log ((x : Real) ^ (1/4 : Real)) <= log X at l
          rw [log_rpow xp] at l
          linarith
        have cmp := factorRate_compare hl (yp.trans_le lo) (by exact_mod_cast hi) scale
        calc
          _ <= C*X*factorRate X := hN X bigX (Exists.intro k rfl)
          _ <= C*X*(4*factorRate x) := mul_le_mul_of_nonneg_left cmp (by positivity)
          _ = _ := by push_cast [X]; ring
      _ = (4*C)*(J.sum (fun k => (2 : Real)^k))*factorRate x := by rw [mul_sum, sum_mul]
      _ <= _ := by
        have pow := SumBlocks.powers_le J (z := x) (by positivity)
          (fun k hk => by exact_mod_cast (mem_filter.mp hk).2.2)
        have le := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left pow (show 0 <= 4*C by positivity)) fx
        exact le.trans (le_of_eq (by ring))
  exact total.trans ((add_le_add initial tail).trans (le_of_eq (by ring)))

end Young.SignedOrders
