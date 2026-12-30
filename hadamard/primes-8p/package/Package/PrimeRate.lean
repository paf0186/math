import Package.Screen
import PrimeOrders.Primes.Quantitative

open Filter Finset Real
open scoped Classical
noncomputable section

namespace Young.SignedOrders
open PrimeOrders PrimeOrders.Primes

private theorem factorRate_floor {x : Real} (large : exp 1 <= log x) :
    1 / log x ^ 2 <= factorRate x / log x := by
  have lp : 0 < log x := (exp_pos _).trans_le large
  have one : 1 <= log x := (one_le_exp zero_le_one).trans large
  have num : 1 <= log (log x) := by
    simpa only [log_exp] using log_le_log (exp_pos 1) large
  have lo : 1 / log x <= factorRate x := by
    unfold factorRate
    calc
      _ = (1 / log x) ^ (1 : Real) := (Real.rpow_one _).symm
      _ <= (1 / log x) ^ (3/16 : Real) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (by field_simp; exact one) (by norm_num)
      _ <= _ := Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right num lp.le) (by norm_num)
  calc
    _ = (1 / log x) / log x := by ring
    _ <= _ := div_le_div_of_nonneg_right lo lp.le

private theorem factorRate_compare {X x : Real} (large : exp 1 <= log X)
    (Xp : 0 < X) (le : X <= x) (scale : log x <= 4*log X) :
    factorRate X / log X <= 16 * (factorRate x / log x) := by
  have logs := log_le_log Xp le
  have LP : 0 < log X := (exp_pos _).trans_le large
  have lp := LP.trans_le logs
  have L : 0 <= log (log X) := log_nonneg ((one_le_exp zero_le_one).trans large)
  have l : 0 <= log (log x) := L.trans (log_le_log LP logs)
  have base : log (log X) / log X <= 4 * (log (log x) / log x) := by
    apply (div_le_div_of_nonneg_right (log_le_log LP logs) LP.le).trans
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left scale l]
  have bound : factorRate X <= 4 * factorRate x := by
    unfold factorRate
    apply (Real.rpow_le_rpow (by positivity) base (by norm_num)).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : Real) <= 4)
        (by norm_num : (3/16 : Real) <= 1))
  have fx : 0 <= factorRate x := Real.rpow_nonneg (div_nonneg l lp.le) _
  apply (div_le_div_of_nonneg_right bound LP.le).trans
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left scale fx]

/- Use the dyadic and valuation covers in SumBlocks with the new rate,
   following the summation in Farrell 2612.11821, Sections 8 and 9.3. -/
private theorem prime_rate_of_blocks {F : Nat -> Prop} (upper : BlockUpper (fun p => Not (F p)) factorRate) :
    RatePrime F := by
  refine upper.elim fun C hc => ?_
  have cp := hc.1
  refine (eventually_atTop.mp hc.2).elim fun N hN => ?_
  let A := 2 + 32*C
  refine Exists.intro (1 + 2*A) (And.intro (by dsimp [A]; positivity) ?_)
  filter_upwards [eventually_ge_atTop (1 : Real),
    SumBlocks.quarter_large.eventually (eventually_ge_atTop (N : Real)),
    (tendsto_log_atTop.comp SumBlocks.quarter_large).eventually_ge_atTop (exp 1),
    PrimesReview.log_pow_le_rpow 2 1 (by norm_num : (0 : Real) < 1/4)]
    with x x1 big lq saving
  let q := SumBlocks.quarter x
  let density := factorRate x / log x
  have xp : 0 < x := zero_lt_one.trans_le x1
  have qp : 0 < q := SumBlocks.quarter_pos xp
  have qsq : q*q = sqrt x := SumBlocks.quarter_sq xp
  have qle : q <= sqrt x := by
    change x ^ (1/4 : Real) <= sqrt x
    rw [sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have lx := lq.trans (log_le_log qp (qle.trans (Real.sqrt_le_self_iff.mpr (Or.inr x1))))
  have lp : 0 < log x := (exp_pos _).trans_le lx
  have floor := factorRate_floor lx
  have dp : 0 < density := lt_of_lt_of_le (by positivity) floor
  have qc : 1 <= q*density := by
    rw [one_mul] at saving
    calc
      _ = log x ^ 2 * (1 / log x ^ 2) := by field_simp
      _ <= _ := mul_le_mul saving floor (by positivity) qp.le
  have levels (j : Nat) (one : 1 <= j) (cap : (2 : Real)^j <= sqrt x) :
      countAt (fun p => Not (F p)) x j <= (x/2^j)*(A*density) := by
    have scale : sqrt x <= x/2^j := by
      field_simp
      nlinarith only [Real.sq_sqrt xp.le, mul_le_mul_of_nonneg_left cap (sqrt_nonneg x)]
    have small : q <= (x/2^j)*density := by
      calc
        _ <= q*(q*density) := le_mul_of_one_le_right qp.le qc
        _ = sqrt x * density := by rw [<- mul_assoc, qsq]
        _ <= _ := mul_le_mul_of_nonneg_right scale dp.le
    apply (SumBlocks.at_bound (fun p => Not (F p)) xp qp
      (show 0 <= 16*C*density by positivity) j ?_).trans
    . calc
        _ <= 2*((x/2^j)*density) + 2*(x/2^j)*(16*C*density) :=
          add_le_add (mul_le_mul_of_nonneg_left small (by norm_num : (0 : Real) <= 2)) le_rfl
        _ = _ := by dsimp [A]; ring
    intro k lo hi
    let X := (2 : Nat)^k
    have eq : (X : Real) = (2 : Real)^k := by unfold X; push_cast; rfl
    have qX : q <= (X : Real) := by rwa [eq]
    have Xx : (X : Real) <= x := by
      rw [eq]
      exact hi.trans (div_le_self xp.le (by exact_mod_cast Nat.one_le_two_pow (n := j)))
    have size := log_le_log qp qX
    have sc : log x <= 4*log X := by
      change log (x ^ (1/4 : Real)) <= log X at size
      rw [log_rpow xp] at size
      linarith only [size]
    apply (hN X (Nat.cast_le.mp (big.trans qX)) (Exists.intro k rfl) j one).trans
    calc
      _ = C*X*(factorRate X / log X) := by ring
      _ <= C*X*(16*density) := mul_le_mul_of_nonneg_left
        (factorRate_compare (lq.trans size) (qp.trans_le qX) Xx sc) (by positivity)
      _ = _ := by rw [eq]; ring
  have tail : sqrt x <= x*density := by
    calc
      _ <= sqrt x * (q*density) := le_mul_of_one_le_right (sqrt_nonneg _) qc
      _ <= sqrt x * (sqrt x * density) := by gcongr
      _ = _ := by rw [<- mul_assoc, Real.mul_self_sqrt xp.le]
  calc
    _ <= sqrt x + 2*x*(A*density) :=
      SumBlocks.all_bound _ x1 (by dsimp [A]; positivity) levels
    _ <= x*density + 2*x*(A*density) := add_le_add tail le_rfl
    _ = _ := by dsimp [density]; ring

private theorem class_block_upper (cost : BadCofactors .extended) (b : Nat)
    (i : Fin 32) (mass : RateMass b i) :
    BlockUpper (fun p => Not (succeeds b .extended (rateFills b i) p)) factorRate := by
  refine mass.elim fun C hc => ?_
  apply exponential_upper cost (T := rateFills b i) ?_ ?_ ?_ hc.1 hc.2 b
  . intro X p hp
    exact (mem_filter.mp (rateFills_onGrid hp)).2
  . intro X p hp
    exact grid_sieve (dvd_refl 8) p (rateFills_onGrid hp)
  . filter_upwards [log_large (exp 1)] with X large
    exact factorRate_floor large

private theorem class_hit_of_succeeds {b P j m : Nat} {i : Fin 32} (odd : Odd m)
    (eq : P = 2^j*m+1) (h : succeeds b .extended (rateFills b i) P) :
    ClassHit b i m := by
  refine h.elim fun k hk => hk.elim fun n hn => hn.elim fun X hx => ?_
  have prod := Nat.add_right_cancel (eq.symm.trans hx.2.2.1)
  have same := eq_exponent odd hx.2.1 prod
  subst k
  have mn := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) prod
  subst n
  exact Exists.intro X hx.2.2.2

private theorem all_class_blocks (b : Nat)
    (classes : forall i : Fin 32,
      BlockUpper (fun p => Not (succeeds b .extended (rateFills b i) p)) factorRate) :
    BlockUpper (fun p => Not (AtOddPart (Hit b) p)) factorRate := by
  choose C cp up using classes
  refine Exists.intro (Finset.univ.sum C)
    (And.intro (Finset.sum_pos (fun i _ => cp i) Finset.univ_nonempty) ?_)
  filter_upwards [Filter.eventually_all.mpr up] with X upper dx j hj
  let block (F : Nat -> Prop) := (sample X j).filter fun m => F (2^j*m+1)
  have mem_block (F : Nat -> Prop) (m : Nat) :
      Membership.mem (block F) m <-> (Membership.mem (sample X j) m /\ F (2^j*m+1)) :=
    mem_filter
  let misses (i : Fin 32) := block fun p => Not (succeeds b .extended (rateFills b i) p)
  have cover : block (fun p => Not (AtOddPart (Hit b) p)) <= Finset.univ.biUnion misses := by
    intro m hm
    have mem := (mem_block (fun p => Not (AtOddPart (Hit b) p)) m).mp hm
    have no := mem.2
    have odd := (mem_filter.mp mem.1).2.1
    have ex : Exists fun i : Fin 32 => Not (succeeds b .extended (rateFills b i) (2^j*m+1)) := by
      by_contra! all
      have hit := of_class_hits odd (fun i => class_hit_of_succeeds (j := j) odd rfl (all i))
      exact no (Exists.intro j (Exists.intro m (And.intro hj (And.intro odd (And.intro rfl hit)))))
    refine ex.elim fun i hi => ?_
    exact mem_biUnion.mpr (Exists.intro i (And.intro (mem_univ _)
      ((mem_block (fun p => Not (succeeds b .extended (rateFills b i) p)) m).mpr
        (And.intro mem.1 hi))))
  calc
    _ <= (Finset.univ.sum fun i => ((misses i).card : Real)) := by
      rw [<- Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)
    _ <= Finset.univ.sum (fun i => C i * X / log X * factorRate X) :=
      sum_le_sum fun i _ => upper i dx j hj
    _ = _ := by simp only [div_eq_mul_inv, sum_mul]

/-- The odd parts of odd prime predecessors failing the signed test obey
the quantitative bound from the reciprocal mass of the residue filters.
The avoidance and cofactor estimates are those of Farrell 2612.11821,
Sections 9.1 to 9.3. -/
theorem primeRate (g : G) (b : Nat) (mass : forall i : Fin 32, RateMass b i) :
    RatePrime (AtOddPart (Hit b)) := by
  have cost := bad_cofactors (Or.inr rfl)
    (full_to_grid (full_si g) .extended) grid_of_integral few_cofactors
  exact prime_rate_of_blocks (all_class_blocks b
    (fun i => class_block_upper cost b i (mass i)))

end Young.SignedOrders
