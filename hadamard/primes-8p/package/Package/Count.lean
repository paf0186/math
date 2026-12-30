import Package.Hits
import PrimeOrders.Primes.Quantitative

/- Farrell 2612.11821, Sections 5 to 7 and 9.3. The classes 1 and 9
   modulo 16 both retain divergent mass after the original test.
   One of the two cofactor classes then satisfies Safe. -/
open Filter Finset Real
open scoped Classical
noncomputable section
namespace Young.SignedOrders
open PrimeOrders PrimeOrders.Primes

private def gridClass (one : Bool) (X : Nat) :=
  (onGridFills .extended X 8).filter fun p => p % 16 = if one then 1 else 9

private def classFills (b : Nat) (one : Bool) (X : Nat) :=
  (eligibleFills b .extended X).filter fun p => p % 16 = if one then 1 else 9

private theorem classFills_split (b : Nat) (one : Bool) (X : Nat) :
    classFills b one X = (gridClass one X).filter (originalTest b) := by
  ext p
  simp only [classFills, gridClass, eligibleFills, mem_filter]
  tauto

private theorem grid_mod (X p : Nat) (hp : Membership.mem (onGridFills .extended X 8) p) :
    p % 16 = 1 \/ p % 16 = 9 := by
  have mem := grid_sieve (dvd_refl 8) p hp
  have h := Nat.dvd_iff_mod_eq_zero.mp mem.2.1
  have := mem.1.two_le
  omega

private theorem gridClass_one (X : Nat) :
    gridClass true X = onGridFills .extended X 16 := by
  ext p
  simp only [gridClass, onGridFills, fills, mem_filter, Nat.dvd_iff_mod_eq_zero]
  constructor
  . intro h
    have pr := h.1.1.2.1
    have pp := pr.two_le
    have res : p % 16 = 1 := h.2
    exact And.intro (And.intro h.1.1.1 (And.intro pr (by omega))) h.1.2
  . intro h
    have pr := h.1.2.1
    have pp := pr.two_le
    have res := h.1.2.2
    exact And.intro (And.intro (And.intro h.1.1 (And.intro pr (by omega))) h.2)
      (show p % 16 = 1 by omega)

private theorem gridClass_mass_sum (X : Nat) :
    massT (gridClass true X) + massT (gridClass false X) =
      massT (onGridFills .extended X 8) := by
  have eq : gridClass false X =
      (onGridFills .extended X 8).filter (fun p => Ne (p % 16) 1) := by
    apply filter_congr
    intro p hp
    change p % 16 = 9 <-> Ne (p % 16) 1
    have := grid_mod X p hp
    omega
  rw [eq]
  exact sum_filter_add_sum_filter_not _ _ _

private theorem cutoff_margin :
    Filter.Eventually (fun X : Nat => log (log (cutoff .extended X)) <= log (log X) / 2) atTop := by
  have logSmall := (Real.isLittleO_log_id_atTop.bound
    (by norm_num : (0 : Real) < 1/4))
  have t : Tendsto (fun X : Nat => log (log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := Real)))
  filter_upwards [t.eventually logSmall, large_loglog (4 * log 4000),
    large_loglog 1, log_large 1] with X sm h h1 l
  rw [cutoff, log_pow, Nat.cast_ofNat, log_mul (by norm_num) (by linarith : Ne (log (log X)) 0)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (by linarith : 0 <= log (log X))]
    at sm
  linarith [le_abs_self (log (log (log X)))]

private theorem gridClass_mass :
    Filter.Eventually (fun X : Nat => forall one,
      log (log X) / 16 - 100 <= massT (gridClass one X)) atTop := by
  filter_upwards [grid_mass .extended, cutoff_margin, large_loglog 16]
    with X mass cut big one
  have h8 := mass 8 dyadic_eight (by push_cast; linarith)
  have h16 := mass 16 (Exists.intro 4 rfl) (by exact_mod_cast big)
  have eq := gridClass_mass_sum X
  rw [gridClass_one] at eq
  unfold mainMass at h8 h16
  norm_num [show Nat.totient 8 = 4 by decide, show Nat.totient 16 = 8 by decide] at h8 h16
  cases one
  . linarith only [eq, h8.1, h16.2, cut]
  . rw [gridClass_one]
    linarith only [h16.1, cut]

private theorem classFills_mass (orig : BadCofactors .original) (b : Nat) :
    Exists fun C : Real => 0 <= C /\ Filter.Eventually (fun X : Nat => forall one,
      log (log X) / 16 - C <= massT (classFills b one X)) atTop := by
  let f := missTerm (fun p => Not (originalTest b p))
  have hs : Summable f := summable_misses _ (first_upper orig b)
  have hn (p : Nat) : 0 <= f p := by
    unfold f missTerm
    split <;> positivity
  refine Exists.intro (100 + 2 * tsum f) (And.intro ?_ ?_)
  . exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (tsum_nonneg hn))
  filter_upwards [gridClass_mass] with X mass one
  let T := gridClass one X
  have loss : massT T <= massT (classFills b one X) + 2 * T.sum f := by
    rw [classFills_split]
    change massT T <= massT (T.filter (originalTest b)) + 2 * T.sum f
    unfold massT
    rw [sum_filter, mul_sum, <- sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have pr := (grid_sieve (dvd_refl 8) p (mem_filter.mp hp).1).1
    have two : (2 : Real) <= p := by exact_mod_cast pr.two_le
    by_cases h : originalTest b p
    . simp [missTerm, h]
    . simp only [h, ite_false, missTerm, pr, not_false_eq_true, and_self, ite_true, zero_add]
      have hp0 : (0 : Real) < p := by linarith
      have hp1 : 0 < (p : Real) - 1 := by linarith
      field_simp
      linarith
  have sum := hs.sum_le_tsum T (fun p _ => hn p)
  linarith only [loss, sum, mass one]

private theorem class_span (b : Nat) (one : Bool) {X p : Nat}
    (hp : Membership.mem (classFills b one X) p) : Exists fun r => InScale .extended X p r :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2

private theorem class_sieve (b : Nat) (one : Bool) (X : Nat) :
    SieveSet X (classFills b one X) :=
  fun p hp => grid_sieve (dvd_refl 8) p (mem_filter.mp (mem_filter.mp hp).1).1

private theorem safe_mod_sixteen {n : Nat} (h : n % 16 = 9 \/ n % 16 = 13) : Safe n := by
  rcases h with h | h
  . exact Or.inr (Or.inr (Or.inl h))
  . exact Or.inr (Or.inl (And.intro (by omega) (by omega)))

private theorem safe_residues {n t : Nat} (odd : n % 2 = 1)
    (eq : (9 * (t % 16)) % 16 = n % 16) : Safe n \/ Safe t := by
  by_cases three : n % 4 = 3
  . exact Or.inl (Or.inl three)
  by_cases h : n % 16 = 9 \/ n % 16 = 13
  . exact Or.inl (safe_mod_sixteen h)
  have rem : n % 16 = 1 \/ n % 16 = 5 := by omega
  exact Or.inr (safe_mod_sixteen (by omega))

private theorem safe_choice {m p q : Nat} (om : Odd m) (hp : p % 16 = 1)
    (hq : q % 16 = 9) (dp : Dvd.dvd p m) (dq : Dvd.dvd q m) :
    Safe (m/p) \/ Safe (m/q) := by
  have pm := congrArg (fun n : Nat => n % 16) (Nat.mul_div_cancel' dp)
  have qm := congrArg (fun n : Nat => n % 16) (Nat.mul_div_cancel' dq)
  change (p * (m/p)) % 16 = m % 16 at pm
  change (q * (m/q)) % 16 = m % 16 at qm
  rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod] at pm
  rw [Nat.mul_mod, hq] at qm
  have hm := Nat.odd_iff.mp om
  exact safe_residues (by omega) (qm.trans pm.symm)

private def hitWith (b : Nat) (one : Bool) (m : Nat) : Prop :=
  Exists fun X : Nat => Dyadic X /\ b <= X /\ X <= m /\ m < 2*X /\ PrimeOrders.Primes.hits .extended X m (classFills b one X)

private theorem hit_of_pair {b m : Nat} (om : Odd m)
    (h1 : hitWith b true m) (h9 : hitWith b false m) : Hit b m := by
  refine h1.elim fun X hx => h9.elim fun Y hy => ?_
  refine hx.2.2.2.2.elim fun p hp => hy.2.2.2.2.elim fun q hq => ?_
  have pm := mem_filter.mp hp.1
  have qm := mem_filter.mp hq.1
  rcases safe_choice om pm.2 qm.2 hp.2.1 hq.2.1 with h | h
  . exact Exists.intro X (And.intro hx.1 (And.intro hx.2.1 (And.intro hx.2.2.1
      (And.intro hx.2.2.2.1 (Exists.intro p (And.intro (mem_filter.mpr
        (And.intro pm.1 h)) hp.2))))))
  . exact Exists.intro Y (And.intro hy.1 (And.intro hy.2.1 (And.intro hy.2.2.1
      (And.intro hy.2.2.2.1 (Exists.intro q (And.intro (mem_filter.mpr
        (And.intro qm.1 h)) hq.2))))))

private theorem class_block_upper (orig : BadCofactors .original)
    (cost : BadCofactors .extended) (b : Nat) (one : Bool) :
    BlockUpper (fun p => Not (succeeds b .extended (classFills b one) p)) (rate .original) := by
  refine (classFills_mass orig b).elim fun C h => ?_
  apply exponential_upper cost (fun _ _ hp => class_span b one hp) (class_sieve b one)
    _ (exp_pos C) _ b
  . filter_upwards [log_large (exp 1)] with X big
    exact SumBlocks.density_ge .original big
  . filter_upwards [h.2, large_loglog 0, log_large 1] with X h big l
    rw [rate, Real.rpow_def_of_pos (by linarith : 0 < log X), <- exp_add, exp_le_exp]
    linarith only [h one, big]

private theorem original_rate_small {eps : Real} (he : 0 < eps) :
    Filter.Eventually (fun x : Real => rate .original x <= eps) atTop := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (-40 * log eps)]
    with x big h
  rw [rate, Real.rpow_def_of_pos (by linarith : 0 < log x), <- exp_log he, exp_le_exp]
  change -40 * log eps <= log (log x) at h
  linarith

private theorem prime_hitWith {b P : Nat} {one : Bool}
    (h : succeeds b .extended (classFills b one) P) : AtOddPart (hitWith b one) P := by
  refine h.elim fun j hj => hj.elim fun m hm => hm.elim fun X hx => ?_
  exact Exists.intro j (Exists.intro m (And.intro hx.1 (And.intro hx.2.1
    (And.intro hx.2.2.1 (Exists.intro X hx.2.2.2)))))

private theorem prime_two_hits {b P : Nat}
    (h1 : succeeds b .extended (classFills b true) P)
    (h9 : succeeds b .extended (classFills b false) P) :
    AtOddPart (Hit b) P := by
  refine (prime_hitWith h1).elim fun j hj => hj.elim fun m hm => ?_
  refine (prime_hitWith h9).elim fun i hi => hi.elim fun n hn => ?_
  have ee := Nat.add_right_cancel (hm.2.2.1.symm.trans hn.2.2.1)
  have ij := eq_exponent hm.2.1 hn.2.1 ee
  subst i
  have mn := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) ee
  subst n
  exact Exists.intro j (Exists.intro m (And.intro hm.1 (And.intro hm.2.1
    (And.intro hm.2.2.1 (hit_of_pair hm.2.1 hm.2.2.2 hn.2.2.2)))))

private theorem countAll_cover {F K L : Nat -> Prop} {x : Real}
    (sub : forall p, F p -> K p \/ L p) :
    countAll F x <= countAll K x + countAll L x := by
  unfold countAll
  rw [<- Nat.cast_add]
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  have hm := mem_filter.mp hp
  refine (sub p hm.2).elim (fun h => ?_) (fun h => ?_)
  . exact mem_union.mpr (Or.inl (mem_filter.mpr (And.intro hm.1 h)))
  . exact mem_union.mpr (Or.inr (mem_filter.mpr (And.intro hm.1 h)))

private theorem count_prime (orig : BadCofactors .original)
    (cost : BadCofactors .extended) (b : Nat) : AlmostPrime (AtOddPart (Hit b)) := by
  let failsOne := fun p => Not (succeeds b .extended (classFills b true) p)
  let failsNine := fun p => Not (succeeds b .extended (classFills b false) p)
  refine ((sum_blocks failsOne .original).1 (class_block_upper orig cost b true)).elim
    fun C hC => ?_
  refine ((sum_blocks failsNine .original).1 (class_block_upper orig cost b false)).elim
    fun D hD => ?_
  intro eps he
  have sumPos : 0 < C + D := add_pos hC.1 hD.1
  have small := original_rate_small (div_pos he sumPos)
  have cover (x : Real) : countAll (fun p => Not (AtOddPart (Hit b) p)) x <=
      countAll failsOne x + countAll failsNine x := by
    apply countAll_cover
    intro p no
    by_cases yes : succeeds b .extended (classFills b true) p
    . exact Or.inr (fun h => no (prime_two_hits yes h))
    . exact Or.inl yes
  filter_upwards [hC.2, hD.2, small, eventually_ge_atTop 2] with x u v s x2
  have e : (C+D) * rate .original x <= eps := by
    field_simp [sumPos.ne'] at s
    linarith only [s]
  have pos : 0 <= x / log x := div_nonneg (by linarith) (log_nonneg (by linarith))
  calc
    _ <= (C*x/log x)*rate .original x + (D*x/log x)*rate .original x :=
      (cover x).trans (add_le_add u.1 v.1)
    _ = (C+D)*rate .original x * (x/log x) := by ring
    _ <= _ := mul_le_mul_of_nonneg_right e pos

/- Apply Farrell 2612.09452, Theorem 2.5, with residue zero excluded
   at the primes in T. -/
theorem integer_sieve {X Q : Nat} {T : Finset Nat} (xp : 0 < X) (qp : 0 < Q) :
    ((avoids (Ico X (2*X)) T).card : Real) *
      ((Icc 1 Q).filter Squarefree).sum
        (Sieve2.hfac fun p : Nat => if Membership.mem T p then 1 else 0) <=
      36 * ((X : Real) + (Q : Real)^2) := by
  let B := avoids (Ico X (2*X)) T
  let A := B.image fun m : Nat => (m : Int)
  let w := fun p : Nat => if Membership.mem T p then 1 else 0
  have span : forall n, Membership.mem A n -> (X : Int)-1 < n /\ n <= (X : Int)-1+X := by
    intro n hn
    refine (mem_image.mp hn).elim fun m hm => ?_
    rw [<- hm.2]
    have loc := mem_Ico.mp (mem_filter.mp hm.1).1
    omega
  have wlt {p : Nat} (pr : p.Prime) : w p < p := by
    have := pr.two_le
    unfold w
    split <;> omega
  have residues (p : Nat) (pr : p.Prime) :
      (A.image fun n => n % (p : Int)).card <= p-w p := by
    let R := (range p).filter fun r => Membership.mem T p -> Ne r 0
    have cardR : R.card = p-w p := by
      by_cases hp : Membership.mem T p
      . have eq : R = (range p).erase 0 := by
          ext r
          simp [R, hp, and_comm]
        rw [eq, card_erase_of_mem (mem_range.mpr pr.pos), card_range]
        simp [w, hp]
      . simp [R, w, hp]
    rw [<- cardR]
    apply card_le_card_of_injOn Int.toNat
    . intro r hr
      refine (mem_image.mp hr).elim fun a ha => (mem_image.mp ha.1).elim fun m hm => ?_
      rw [<- ha.2, <- hm.2, <- Int.natCast_emod, Int.toNat_natCast]
      exact mem_filter.mpr (And.intro (mem_range.mpr (Nat.mod_lt m pr.pos)) (fun hp h =>
        (mem_filter.mp hm.1).2 p hp (Nat.dvd_of_mod_eq_zero h)))
    . intro r hr s hs eq
      refine (mem_image.mp hr).elim fun a ha => (mem_image.mp hs).elim fun c hc => ?_
      have p0 : (0 : Int) < p := by exact_mod_cast pr.pos
      have hr0 := (Int.emod_nonneg a p0.ne').trans ha.2.le
      have hs0 := (Int.emod_nonneg c p0.ne').trans hc.2.le
      omega
  have sieve := Sieve2.arith_large_sieve A ((X : Int)-1) (N := X) (Q := Q)
    span qp xp w (fun p pr _ => And.intro (wlt pr) (residues p pr))
  have cardA : A.card = B.card := card_image_of_injective _ Nat.cast_injective
  rw [cardA] at sieve
  exact sieve

private theorem integer_avoidance {X : Nat} {T : Finset Nat}
    (xp : 0 < X) (qp : 0 < Upper.limit X) (ht : SieveSet X T) :
    ((avoids (Ico X (2*X)) T).card : Real) * massT T <= 72*X := by
  let B := avoids (Ico X (2*X)) T
  let Q := Upper.limit X
  let w := fun p : Nat => if Membership.mem T p then 1 else 0
  have wlt {p : Nat} (pr : p.Prime) : w p < p := by
    have := pr.two_le
    unfold w
    split <;> omega
  have included (p : Nat) (hp : Membership.mem T p) :
      Membership.mem ((Icc 1 Q).filter Squarefree) p := by
    have grid := ht p hp
    exact mem_filter.mpr (And.intro (mem_Icc.mpr
      (And.intro grid.1.one_le (Nat.le_floor grid.2.2))) grid.1.squarefree)
  have low : massT T <= ((Icc 1 Q).filter Squarefree).sum (Sieve2.hfac w) := by
    calc
      massT T = T.sum (Sieve2.hfac w) := by
        apply sum_congr rfl
        intro p hp
        simp [Sieve2.hfac, (ht p hp).1.primeFactors, w, hp]
      _ <= _ := sum_le_sum_of_subset_of_nonneg (fun p hp => included p hp) (fun q _ _ =>
        prod_nonneg fun p hp => by
          have lt := wlt (Nat.prime_of_mem_primeFactors hp)
          exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast lt.le)))
  have bound : (Q : Real)^2 <= X := by
    exact_mod_cast (Nat.pow_le_pow_right qp (by decide : 2 <= 10)).trans (Upper.limit_pow X)
  calc
    _ <= (B.card : Real) * ((Icc 1 Q).filter Squarefree).sum (Sieve2.hfac w) :=
      mul_le_mul_of_nonneg_left low (by positivity)
    _ <= 36 * ((X : Real) + (Q : Real)^2) := integer_sieve xp qp
    _ <= _ := by linarith

/- Charge every missed hit that has a divisor to a failed cofactor.
   The argument of PrimeOrders.Primes.block_charge uses the same
   cover for prime samples. -/
theorem integer_charge (cost : BadCofactors .extended) :
    Filter.Eventually (fun X : Nat => Dyadic X -> forall T : Finset Nat,
      (forall p, Membership.mem T p -> Exists fun r => InScale .extended X p r) ->
      (((Ico X (2*X)).filter fun m => Not (PrimeOrders.Primes.hits .extended X m T)).card : Real) <=
        ((avoids (Ico X (2*X)) T).card : Real) + 64000*X/log X^3) atTop := by
  filter_upwards [cost, log_large 1, eventually_gt_atTop 0] with X fails h xp dx T span
  have lp : 0 < log X := by linarith
  choose! R hR using span
  let B := Ico X (2*X)
  let E := fun p => badFor X p (R p)
  let A := avoids B T
  have card : (B.filter fun m => Not (PrimeOrders.Primes.hits .extended X m T)).card <=
      A.card + T.sum (fun p => (E p).card) := by
    refine (card_le_card ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    intro m hm
    have mem := mem_filter.mp hm
    have loc := mem_Ico.mp mem.1
    by_cases has : Exists fun p => Membership.mem T p /\ Dvd.dvd p m
    . refine has.elim fun p h => mem_union.mpr (Or.inr
        (mem_biUnion.mpr (Exists.intro p (And.intro h.1 ?_))))
      exact charge_pair dx (hR p h.1) loc.1 loc.2 h.2 (fun pass => mem.2
        (Exists.intro p (And.intro h.1 (And.intro h.2
          (Exists.intro (R p) (And.intro (hR p h.1) pass))))))
    . exact mem_union.mpr (Or.inl (mem_filter.mpr
        (And.intro mem.1 fun p hp dv => has (Exists.intro p (And.intro hp dv)))))
  have weights : (T.sum (fun p => Inv.inv (p : Real))) <= 1+log X := by
    apply le_trans _ (harmonic_le_one_add_log X)
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    . intro p hp
      have z := hR p hp
      exact mem_Icc.mpr (And.intro ((grid_pos z.1).trans z.2.1)
        (z.2.2.trans (grid_le xp z.1)))
    . intros
      positivity
  have badBound (p : Nat) (hp : Membership.mem T p) :
      ((E p).card : Real) <= (32000*X/log X^4)*Inv.inv (p : Real) := by
    have z := hR p hp
    have rp := grid_pos z.1
    have pp := rp.trans z.2.1
    apply (Nat.cast_le.mpr card_image_le).trans
    apply (fails dx _ z.1).trans
    rw [Nat.cast_div (grid_dvd dx z.1) (by positivity)]
    have le : (p : Real) <= 2*R p := by exact_mod_cast z.2.2
    field_simp
    linarith
  change ((B.filter fun m => Not (PrimeOrders.Primes.hits .extended X m T)).card : Real) <= (A.card : Real) + _
  refine (Nat.cast_le.mpr card).trans ?_
  rw [Nat.cast_add, Nat.cast_sum]
  apply add_le_add_right
  refine (sum_le_sum badBound).trans ?_
  rw [<- mul_sum]
  calc
    _ <= (32000*X/log X^4)*(2*log X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by field_simp; ring

def oddBlockMisses (b X : Nat) :=
  (Ico X (2*X)).filter fun m => Odd m /\ Not (Hit b m)

private theorem odd_block (orig : BadCofactors .original)
    (cost : BadCofactors .extended) (b : Nat) {eps : Real} (he : 0 < eps) :
    Filter.Eventually (fun X : Nat => Dyadic X ->
      ((oddBlockMisses b X).card : Real) <= eps * X) atTop := by
  refine (classFills_mass orig b).elim fun C hC => ?_
  have power := (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1/10)).comp
    (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [integer_charge cost, hC.2, large_loglog (16*(C + 288/eps)),
    log_large (max 1 (256000/eps)), power.eventually_ge_atTop 1, eventually_ge_atTop b,
    eventually_gt_atTop 0] with X charge mass large l pow bx xp dx
  have l1 : 1 <= log X := (le_max_left _ _).trans l
  have costBound : 64000*(X : Real)/log X^3 <= (eps/4)*X := by
    have hpow : log X <= log X^3 := by
      simpa only [pow_one] using (show log X^1 <= log X^3 by gcongr; decide)
    have low : 256000/eps <= log X^3 := ((le_max_right _ _).trans l).trans hpow
    field_simp [he.ne'] at low
    have logPos : 0 < log X := by linarith
    field_simp [logPos.ne']
    linarith only [low]
  have each (one : Bool) :
      (((Ico X (2*X)).filter fun m => Not (PrimeOrders.Primes.hits .extended X m (classFills b one X))).card : Real)
        <= (eps/2)*X := by
    let T := classFills b one X
    let A := avoids (Ico X (2*X)) T
    have qp : 0 < Upper.limit X := Nat.le_floor pow
    have bound := integer_avoidance xp qp (class_sieve b one X)
    have massBound : 288/eps <= massT T := by linarith only [large, mass one]
    have mult : (A.card : Real) * (288/eps) <= 72*X :=
      (mul_le_mul_of_nonneg_left massBound (by positivity)).trans bound
    have avoidBound : (A.card : Real) <= (eps/4)*X := by
      field_simp [he.ne'] at mult
      linarith only [mult]
    have c := charge dx T (fun _ hp => class_span b one hp)
    linarith only [c, avoidBound, costBound]
  let F := fun one => (Ico X (2*X)).filter fun m => Not (PrimeOrders.Primes.hits .extended X m (classFills b one X))
  have cover : forall m, Membership.mem (oddBlockMisses b X) m -> Membership.mem (max (F true) (F false)) m := by
    intro m hm
    have mem := mem_filter.mp hm
    have loc := mem_Ico.mp mem.1
    have has (one : Bool) (h : PrimeOrders.Primes.hits .extended X m (classFills b one X)) : hitWith b one m :=
      Exists.intro X (And.intro dx (And.intro bx (And.intro loc.1 (And.intro loc.2 h))))
    by_cases h : PrimeOrders.Primes.hits .extended X m (classFills b true X)
    . exact mem_union.mpr (Or.inr (mem_filter.mpr (And.intro mem.1 fun h' =>
        mem.2.2 (hit_of_pair mem.2.1 (has true h) (has false h')))))
    . exact mem_union.mpr (Or.inl (mem_filter.mpr (And.intro mem.1 h)))
  have total : ((oddBlockMisses b X).card : Real) <=
      ((F true).card + (F false).card : Nat) := by
    exact_mod_cast (card_le_card cover).trans (card_union_le _ _)
  rw [Nat.cast_add] at total
  linarith only [total, each true, each false]

private theorem count_odd (orig : BadCofactors .original)
    (cost : BadCofactors .extended) (b : Nat) : AlmostOdd (Hit b) := by
  intro eps he
  refine (eventually_atTop.mp (odd_block orig cost b (show 0 < eps/4 by positivity))).elim
    fun a ha => ?_
  have large := (tendsto_natCast_atTop_atTop (R := Real)).eventually_ge_atTop (4*a/eps)
  filter_upwards [large] with x hx
  let S := (Icc 1 x).filter fun m => Odd m /\ Not (Hit b m)
  let J := (range (x+1)).filter fun k => a <= 2^k /\ 2^k <= x
  have cover : forall m, Membership.mem S m ->
      Membership.mem (max (Icc 1 (2*a)) (J.biUnion (fun k => oddBlockMisses b (2^k)))) m := by
    intro m hm
    have mem := mem_filter.mp hm
    have loc := mem_Icc.mp mem.1
    refine (SumBlocks.dyadic_index (show 0 < m by omega)).elim fun k hk => ?_
    by_cases small : 2^k < a
    . exact mem_union.mpr (Or.inl (mem_Icc.mpr (And.intro loc.1 (by omega))))
    . have kJ : Membership.mem J k := mem_filter.mpr (And.intro (mem_range.mpr (by omega))
        (And.intro (le_of_not_gt small) (hk.2.1.trans loc.2)))
      have bad : Membership.mem (oddBlockMisses b (2^k)) m :=
        mem_filter.mpr (And.intro (mem_Ico.mpr hk.2) mem.2)
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr (Exists.intro k (And.intro kJ bad))))
  have total : (S.card : Real) <= ((Icc 1 (2*a)).card : Real) +
      J.sum (fun k => ((oddBlockMisses b (2^k)).card : Real)) := by
    exact_mod_cast (card_le_card cover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have initial : ((Icc 1 (2*a)).card : Real) <= (eps/2)*x := by
    field_simp [he.ne'] at hx
    simp only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hx]
  have tail : (J.sum (fun k => ((oddBlockMisses b (2^k)).card : Real))) <= (eps/2)*x := by
    calc
      _ <= J.sum (fun k => (eps/4)*(2 : Real)^k) := by
        apply sum_le_sum
        intro k hk
        exact_mod_cast ha _ (mem_filter.mp hk).2.1 (Exists.intro k rfl)
      _ = (eps/4)*(J.sum (fun k => (2 : Real)^k)) := by rw [mul_sum]
      _ <= _ := by
        have h := SumBlocks.powers_le J (z := x) (by positivity) (fun k hk => by
          exact_mod_cast (mem_filter.mp hk).2.2)
        linarith only [mul_le_mul_of_nonneg_left h (show 0 <= eps/4 by positivity)]
  linarith only [total, initial, tail]

/-- Under (G), the extended test with safe cofactors succeeds for almost
all odd integers and at the odd parts of almost all odd prime predecessors.
The eligibility cutoff is any fixed `b`. -/
theorem count (g : G) (b : Nat) : AlmostOdd (Hit b) /\ AlmostPrime (AtOddPart (Hit b)) := by
  have orig := cofactor_si (paper_si_of_g g)
  have extended := bad_cofactors (Or.inr rfl)
    (full_to_grid (full_si g) .extended) grid_of_integral few_cofactors
  exact And.intro (count_odd orig extended b) (count_prime orig extended b)

end Young.SignedOrders
