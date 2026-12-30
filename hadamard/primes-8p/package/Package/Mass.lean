import Package.Rates
import PrimeOrders.Primes.Quantitative

open Filter Finset Real
open scoped Classical

noncomputable section
namespace Young.SignedOrders
open PrimeOrders PrimeOrders.Primes

private def residuePrimes (a : Nat) (s : Finset Nat) : Finset Nat :=
  s.filter fun p => p.Prime /\ p % 64 = a

private def countTerm (a p : Nat) : Real :=
  (if p.Prime /\ p % 64 = a then 1 else 0) -
    (if p.Prime /\ p % 64 = 1 then 1 else 0)

private def countDiff (a n : Nat) : Real :=
  (range (n+1)).sum (countTerm a)

private def massDiff (a : Nat) (s : Finset Nat) : Real :=
  massT (residuePrimes a s) - massT (residuePrimes 1 s)

private def weight (p : Nat) : Real := 1 / ((p : Real)-1)

private theorem massDiff_eq_sum (a : Nat) (s : Finset Nat) :
    massDiff a s = s.sum (fun p => countTerm a p * weight p) := by
  unfold massDiff massT residuePrimes
  rw [sum_filter, sum_filter, <- sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp only [countTerm, weight, sub_mul, ite_mul, one_mul, zero_mul]

private theorem classCount_eq_card (a n : Nat) (ha : a < 64) :
    Analytic.classCount 64 n a = (residuePrimes a (range (n+1))).card := by
  simp [Analytic.classCount, residuePrimes, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
    Nat.mod_eq_of_lt ha]

private theorem countDiff_eq (a n : Nat) (ha : a < 64) :
    countDiff a n =
      (Analytic.classCount 64 n a : Real) - (Analytic.classCount 64 n 1 : Real) := by
  have one := classCount_eq_card 1 n (by decide)
  rw [Nat.cast_one] at one
  rw [classCount_eq_card a n ha, one]
  unfold countDiff countTerm residuePrimes
  rw [sum_sub_distrib, sum_boole, sum_boole]

/- The common term cancels in the single-modulus Bombieri-Vinogradov
   bound at exponent two. See Farrell 2612.09452, Prescribed prime odd
   parts, and Analytic.bvSingle in the frozen proof. -/
private theorem countDiff_bound {a : Nat} (ha : a < 64) (hc : a.Coprime 64) :
    Exists fun C : Real => 0 < C /\
      forall n : Nat, 64^4 <= n -> |countDiff a n| <= C * n / log n^2 := by
  refine (Analytic.bvSingle 2).elim fun c hb => ?_
  have cp := hb.1
  have bound := hb.2
  refine Exists.intro (2*c) (And.intro (by positivity) (fun n hn => ?_))
  let u := ZMod.unitOfCoprime a hc
  have h3 : 3 <= n := le_trans (by decide : 3 <= 64^4) hn
  have h := bound n h3 64 (by decide) hn u
  have h1 := bound n h3 64 (by decide) hn 1
  rw [ZMod.coe_unitOfCoprime] at h
  rw [Units.val_one] at h1
  let main : Real := (Nat.primeCounting n : Real) / (64 : Nat).totient
  have diff : countDiff a n =
      ((Analytic.classCount 64 n a : Real) - main) -
        ((Analytic.classCount 64 n 1 : Real) - main) := by
    rw [countDiff_eq a n ha]
    ring
  rw [diff]
  exact (abs_sub _ _).trans ((add_le_add h h1).trans_eq (by ring))

private theorem log_drop {x : Real} (hx : 2 < x) :
    1 / (x * log x^2) <= 1 / log (x-1) - 1 / log x := by
  have hp : 0 < x-1 := by linarith
  have hl : 0 < log (x-1) := log_pos (by linarith)
  have hl' : 0 < log x := log_pos (by linarith)
  have h := log_le_sub_one_of_pos (div_pos hp (show 0 < x by linarith))
  rw [log_div hp.ne' (show Ne x 0 by linarith),
    show (x-1)/x-1 = -(1/x) by field_simp; ring] at h
  have diff : 1 / x <= log x - log (x-1) := by linarith
  have order := log_le_log hp (by linarith : x-1 <= x)
  calc
    _ = (1/x) / (log x * log x) := by ring
    _ <= (log x - log (x-1)) / (log x * log x) :=
      div_le_div_of_nonneg_right diff (by positivity)
    _ <= (log x - log (x-1)) / (log (x-1) * log x) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_right order hl'.le)
    _ = _ := by field_simp

/- One step of discrete partial summation for the difference of the
   classes. The increment after removing the endpoint term is the
   preceding count discrepancy times the drop in weight. -/
private theorem massDiff_prefix_bound {a : Nat} (ha : a < 64) (hc : a.Coprime 64) :
    Exists fun C : Real => 0 <= C /\
      forall n : Nat, 64^4 <= n -> |massDiff a (range (n+1))| <= C := by
  refine (countDiff_bound ha hc).elim fun C hC => ?_
  have cp := hC.1
  have count := hC.2
  let N : Nat := 64^4
  let R := fun n : Nat => massDiff a (range (n+1)) - countDiff a n * weight n
  have hN : (3 : Nat) <= N := by decide
  have N3 : (3 : Real) <= N := by exact_mod_cast hN
  have logN : 0 < log ((N : Real)-1) := log_pos (by linarith)
  have step (n : Nat) (hn : N <= n) :
      |R (n+1)| <= |R n| + 2*C * (1 / log ((n : Real)-1) - 1 / log n) := by
    have n2 : (2 : Real) < n := by exact_mod_cast (show 2 < n by omega)
    have np : 0 < (n : Real) := by linarith
    have npred : 0 < (n : Real)-1 := by linarith
    have lp : 0 < log n := log_pos (by linarith)
    have drop : weight n - weight (n+1) = 1 / ((n : Real) * ((n : Real)-1)) := by
      unfold weight
      push_cast
      rw [show (n : Real)+1-1 = (n : Real) by ring]
      field_simp
      ring
    have identity : R (n+1) = R n + countDiff a n * (weight n - weight (n+1)) := by
      simp only [R, countDiff, massDiff_eq_sum, sum_range_succ]
      ring
    rw [identity]
    apply (abs_add_le _ _).trans
    have w0 : 0 <= 1 / ((n : Real) * ((n : Real)-1)) :=
      div_nonneg zero_le_one (mul_nonneg np.le npred.le)
    rw [abs_mul, drop, abs_of_nonneg w0]
    apply add_le_add le_rfl
    calc
      _ <= (C * n / log n^2) * (1 / ((n : Real) * ((n : Real)-1))) :=
        mul_le_mul_of_nonneg_right (count n hn) (by positivity)
      _ = C * (1 / (((n : Real)-1) * log n^2)) := by field_simp
      _ <= 2*C * (1 / log ((n : Real)-1) - 1 / log n) := by
        rw [mul_comm (2 : Real) C, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ cp.le
        calc
          _ <= 2 * (1 / ((n : Real) * log n^2)) := by
            rw [show 2 * (1 / ((n : Real) * log n^2)) =
              2 / ((n : Real) * log n^2) by ring]
            field_simp
            nlinarith [mul_nonneg (show 0 <= (n : Real)-2 by linarith)
              (sq_nonneg (log n))]
          _ <= _ := mul_le_mul_of_nonneg_left (log_drop n2) (by norm_num)
  have rem (n : Nat) (hn : N <= n) :
      |R n| <= |R N| + 2*C * (1 / log ((N : Real)-1) - 1 / log ((n : Real)-1)) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      refine (step n hn).trans ?_
      push_cast
      rw [add_sub_cancel_right]
      linarith only [ih]
  refine Exists.intro (|R N| + 2*C / log ((N : Real)-1) + 2*C / log ((N : Real)-1)^2)
    (And.intro (by positivity) (fun n hn => ?_))
  have n2 : (2 : Real) < n := by exact_mod_cast (show 2 < n by omega)
  have lp : 0 < log n := log_pos (by linarith)
  have npred : 0 < (n : Real)-1 := by linarith
  have Nle : (N : Real) <= n := by exact_mod_cast hn
  have log_le : log ((N : Real)-1) <= log n :=
    log_le_log (by linarith : 0 < (N : Real)-1) (by linarith)
  have hrem := rem n hn
  have w0 : 0 <= weight n := div_nonneg zero_le_one npred.le
  have last : |countDiff a n * weight n| <= 2*C / log ((N : Real)-1)^2 := by
    rw [abs_mul, abs_of_nonneg w0]
    calc
      _ <= C * n / log n^2 * weight n :=
        mul_le_mul_of_nonneg_right (count n hn) w0
      _ = C * ((n : Real) / ((n : Real)-1)) / log n^2 := by unfold weight; ring
      _ <= 2*C / log n^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [mul_comm (2 : Real) C]
        apply mul_le_mul_of_nonneg_left _ cp.le
        field_simp
        linarith
      _ <= _ := div_le_div_of_nonneg_left (by positivity) (pow_pos logN 2)
        (by gcongr)
  rw [show massDiff a (range (n+1)) = R n + countDiff a n * weight n by
    unfold R
    ring]
  refine (abs_add_le _ _).trans ?_
  have logpred : 0 < log ((n : Real)-1) := log_pos (by linarith)
  have nonneg : 0 <= 2*C * (1 / log ((n : Real)-1)) := by positivity
  linarith only [hrem, last, nonneg,
    show 2*C * (1 / log ((N : Real)-1)) = 2*C / log ((N : Real)-1) by ring]

private theorem massDiff_interval (a l n : Nat) (h : l <= n) :
    massDiff a (Ioc l n) = massDiff a (range (n+1)) - massDiff a (range (l+1)) := by
  have eq : Ico (l+1) (n+1) = Ioc l n := by
    ext p
    simp only [mem_Ico, mem_Ioc]
    omega
  simp only [massDiff_eq_sum, <- eq, sum_Ico_eq_sub _ (Nat.add_le_add_right h 1)]

private def outerHi (X : Nat) : Real := (X : Real)^(1/10 : Real)

private def outerInterval (X : Nat) : Finset Nat :=
  Ioc (Nat.floor (cutoff .extended X)) (Nat.floor (outerHi X))

private def massScale (X : Nat) : Real :=
  (log (log X) - log (log (log X))) / 32

private theorem outer_order :
    Filter.Eventually (fun X : Nat => cutoff .extended X <= outerHi X) atTop := by
  filter_upwards [cut_range .extended, cut_small .extended, log_large 2,
    eventually_gt_atTop 0] with X cut small big hx
  have two := big.trans cut.2.1
  have xp : (1 : Real) <= X := by exact_mod_cast (show 1 <= X by omega)
  have top : (X : Real)^(1/20 : Real) <= outerHi X :=
    Real.rpow_le_rpow_of_exponent_le xp (by norm_num)
  have lower : cutoff .extended X <= (cutoff .extended X)^2 := by
    rw [pow_two, <- mul_one (cutoff .extended X)]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left
      ((by norm_num : (1 : Real) <= 2).trans two) ((by norm_num : (0 : Real) <= 2).trans two))
  exact lower.trans (small.trans top)

/- Farrell 2612.11821, equation (7), gives the reciprocal estimate for
   residue one. On the outer interval the two logs differ from the
   expression in massScale by fixed constants. -/
private theorem outer_class_one :
    Filter.Eventually (fun X : Nat =>
      massT (residuePrimes 1 (outerInterval X)) <=
        massScale X + 1) atTop := by
  refine (eventually_atTop.mp (reciprocal_small (show (0 : Real) < 1 by norm_num))).elim
    fun A hA => ?_
  filter_upwards [log_large A, outer_order, cut_range .extended,
    large_loglog 64, log_large 2, eventually_gt_atTop 0] with X hl hab cut ll l hx
  have lp : 0 < log X := by linarith
  have llp : 0 < log (log X) := by linarith
  have scale : 64 <= log (cutoff .extended X) :=
    ll.trans (log_le_log lp cut.2.1)
  have dy : Dyadic 64 := Exists.intro 6 rfl
  have estimate := (abs_le.mp (hA _ (hl.trans cut.2.1) _ hab 64 dy scale)).2
  have eq : residuePrimes 1 (outerInterval X) = fills 64 (cutoff .extended X) (outerHi X) := by
    ext p
    simp only [residuePrimes, outerInterval, fills, mem_filter, Nat.dvd_iff_mod_eq_zero]
    constructor <;> intro h <;>
      exact And.intro h.1 (And.intro h.2.1 (by have := h.2.1.two_le; omega))
  have ylog : log (log (cutoff .extended X)) = log 4000 + log (log (log X)) := by
    unfold cutoff
    rw [log_pow, Nat.cast_ofNat, log_mul (by norm_num) llp.ne']
  have zlog : log (log (outerHi X)) = log (log X) - log 10 := by
    unfold outerHi
    rw [Real.log_rpow (by exact_mod_cast hx), one_div, inv_mul_eq_div,
      log_div lp.ne' (by norm_num)]
  rw [eq]
  rw [ylog, zlog, show Nat.totient 64 = 32 by decide] at estimate
  unfold massScale
  push_cast at estimate
  linarith only [estimate, log_nonneg (by norm_num : (1 : Real) <= 4000),
    log_nonneg (by norm_num : (1 : Real) <= 10)]

private theorem outer_class_mass {a : Nat} (ha : a < 64) (hc : a.Coprime 64) :
    Exists fun C : Real => Filter.Eventually (fun X : Nat =>
      massT (residuePrimes a (outerInterval X)) <= massScale X + C) atTop := by
  refine (massDiff_prefix_bound ha hc).elim fun C hC => ?_
  have bound := hC.2
  refine Exists.intro (1 + 2*C) ?_
  filter_upwards [outer_class_one, log_large (64^4), cut_range .extended, outer_order]
    with X one size cut ordered
  have lo : 64^4 <= Nat.floor (cutoff .extended X) :=
    Nat.le_floor (by exact_mod_cast size.trans cut.2.1)
  have leFloors := Nat.floor_mono ordered
  have d := (abs_le.mp (bound _ lo)).1
  have d' := (abs_le.mp (bound _ (lo.trans leFloors))).2
  have h := massDiff_interval a _ _ leFloors
  change massDiff a (outerInterval X) = _ at h
  unfold massDiff at h d d'
  linarith only [one, h, d, d']

section

local instance (n : Nat) : Decidable (Safe n) := by
  unfold Safe
  infer_instance

private def rejectedClasses (i : Fin 32) : Finset (Fin 8) :=
  univ.filter fun a => Not (Safe ((2*i.val+1)*(66-(8*a.val+1))))

set_option maxRecDepth 4096 in
private theorem rejectedClasses_card (i : Fin 32) : (rejectedClasses i).card <= 2 := by
  fin_cases i <;> decide

private theorem mem_rejectedClasses (i : Fin 32) (a : Fin 8) :
    Membership.mem (rejectedClasses i) a <-> Not (Safe ((2*i.val+1)*(66-(8*a.val+1)))) := by
  simp [rejectedClasses]

end

private theorem rejected_mass (b : Nat) (i : Fin 32) :
    Exists fun C : Real => Filter.Eventually (fun X : Nat =>
      massT ((eligibleFills b .extended X).filter fun p =>
        Not (Safe ((2*i.val+1)*(66-p%64)))) <= 2*massScale X + C) atTop := by
  have perClass (a : Fin 8) := outer_class_mass
    (show 8*a.val+1 < 64 by omega)
    (show (8*a.val+1).Coprime 64 by
      rw [show (64 : Nat) = 2^6 by decide, Nat.coprime_pow_right_iff (by decide),
        Nat.coprime_two_right, Nat.odd_iff]
      omega)
  choose C bound using perClass
  refine Exists.intro ((rejectedClasses i).sum C) ?_
  filter_upwards [eventually_all.mpr bound, large_loglog 1] with X all ll
  let T := rejectedClasses i
  let S := fun a : Fin 8 => residuePrimes (8*a.val+1) (outerInterval X)
  have disj : Set.PairwiseDisjoint (T : Set (Fin 8)) S := by
    intro a _ b _ ne
    change Disjoint (S a) (S b)
    rw [disjoint_left]
    intro p hp hq
    have ha := (mem_filter.mp hp).2.2
    have hb := (mem_filter.mp hq).2.2
    exact ne (Fin.ext (by omega))
  let missed := (eligibleFills b .extended X).filter fun p =>
    Not (Safe ((2*i.val+1)*(66-p%64)))
  have sub : forall p, Membership.mem missed p -> Membership.mem (T.biUnion S) p := by
    intro p hp
    have he := (mem_filter.mp hp).1
    have grid := (mem_filter.mp he).1
    have loc := mem_filter.mp (mem_filter.mp grid).1
    have hres := Nat.dvd_iff_mod_eq_zero.mp loc.2.2
    have p2 := loc.2.1.two_le
    let a : Fin 8 := Fin.mk (p%64/8) (by omega)
    have eq : 8*a.val+1 = p%64 := by dsimp [a]; omega
    apply mem_biUnion.mpr
    refine Exists.intro a (And.intro ((mem_rejectedClasses i a).mpr ?_)
      (mem_filter.mpr (And.intro loc.1 (And.intro loc.2.1 eq.symm))))
    rw [eq]
    exact (mem_filter.mp hp).2
  have mono := mass_mono sub (fun p hp =>
    ((mem_filter.mp (mem_biUnion.mp hp).choose_spec.2).2).1)
  unfold massT at mono
  rw [sum_biUnion disj] at mono
  have total := sum_le_sum (s := T) (fun a _ => all a)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at total
  have scale0 : 0 <= massScale X := by
    unfold massScale
    linarith only [log_le_sub_one_of_pos (show 0 < log (log X) by linarith)]
  have card : (T.card : Real) <= 2 := by exact_mod_cast rejectedClasses_card i
  have two := mul_le_mul_of_nonneg_right card scale0
  change massT missed <= T.sum (fun a => massT (S a)) at mono
  change T.sum (fun a => massT (S a)) <= _ at total
  change massT missed <= 2*massScale X + T.sum C
  linarith only [total, mono, two]

/-- At least six of the eight classes contribute at the rate
    obtained from discrete partial summation modulo 64. -/
theorem rateMass (g : G) (b : Nat) (i : Fin 32) : RateMass b i := by
  -- The full eligible grid has exponent 1/4 by Farrell 2612.11821, Section 9.3.
  refine (eligible_mass (cofactor_si (paper_si_of_g g)) b .extended).elim fun K hK => ?_
  have kp := hK.1
  have mass := hK.2
  refine (rejected_mass b i).elim fun C loss => ?_
  refine Exists.intro (exp (log K+C)) (And.intro (exp_pos _) ?_)
  filter_upwards [mass, loss, log_large 2, large_loglog 1] with X h l big ll
  have lp : 0 < log X := by linarith
  have llp : 0 < log (log X) := by linarith
  have ratio : 0 < log (log X) / log X := div_pos llp lp
  rw [rate, rpow_def_of_pos ratio, log_div llp.ne' lp.ne',
    show K = exp (log K) by rw [exp_log kp], <- exp_add, exp_le_exp] at h
  have split : massT (rateFills b i X) +
      massT ((eligibleFills b .extended X).filter fun p =>
        Not (Safe ((2*i.val+1)*(66-p%64)))) = massT (eligibleFills b .extended X) :=
    sum_filter_add_sum_filter_not _ _ _
  unfold factorRate
  rw [rpow_def_of_pos ratio, log_div llp.ne' lp.ne', <- exp_add, exp_le_exp]
  unfold massScale at l
  linarith only [h, l, split]

end Young.SignedOrders
