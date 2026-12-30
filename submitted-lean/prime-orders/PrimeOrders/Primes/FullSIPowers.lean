import PrimeOrders.Theta

/- The number of proper prime powers in an interval depends on its
   length and on the number of possible exponents. -/
open Finset
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

private def bases (n h k : Nat) :=
  (Icc 1 (n+h)).filter fun p => Membership.mem (Ioc n (n+h)) (p^k)

/-- For a fixed exponent the difference of the powers is at least
    the square of the difference of the bases. -/
private theorem bases_card (n h k : Nat) (hk : 2 <= k) :
    (bases n h k).card <= Nat.sqrt h + 1 := by
  let s := bases n h k
  by_cases hs : s.Nonempty
  case neg => simp [show bases n h k = {} from not_nonempty_iff_eq_empty.mp hs]
  let a := s.min' hs
  have ha : n < a^k := (mem_Ioc.mp (mem_filter.mp (s.min'_mem hs)).2).1
  have sub : LE.le s (Icc a (a + Nat.sqrt h)) := by
    intro b hb
    have ab : a <= b := min'_le _ _ hb
    have ub : b^k <= n+h := (mem_Ioc.mp (mem_filter.mp hb).2).2
    have gap : a^k + (b-a)^k <= b^k := by
      simpa only [Nat.add_sub_of_le ab] using
        (pow_add_pow_le (Nat.zero_le a) (Nat.zero_le (b-a)) (show Ne k 0 by omega))
    have d : (b-a)^2 <= (b-a)^k := by
      rcases ab.eq_or_lt with eq | lt
      . simp [eq, show Ne k 0 by omega]
      . exact Nat.pow_le_pow_right (by omega : 0 < b-a) hk
    have small : b-a <= Nat.sqrt h := Nat.le_sqrt.mpr (by rw [<- sq]; omega)
    exact mem_Icc.mpr (by omega)
  exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)

private def proper (q a n h : Nat) :=
  (Ioc n (n+h)).filter fun m : Nat =>
    IsPrimePow m /\ Not m.Prime /\ (a : ZMod q) = m

private theorem proper_card {n h Y : Nat} (q a : Nat) (top : n+h <= Y) :
    (proper q a n h).card <= Nat.log 2 Y * (Nat.sqrt h + 1) := by
  let exps := Icc 2 (Nat.log 2 Y)
  let powers := fun k => (bases n h k).image (fun p => p^k)
  have sub : LE.le (proper q a n h) (exps.biUnion powers) := by
    intro m hm
    have u := mem_filter.mp hm
    refine ((isPrimePow_nat_iff m).mp u.2.1).elim fun p ht => ht.elim fun k hk => ?_
    have hp := hk.1
    have pos := hk.2.1
    have eq := hk.2.2
    have big : 2 <= k := by
      by_contra! small
      have one : k = 1 := by omega
      exact u.2.2.1 (by rw [<- eq, one, pow_one]; exact hp)
    have up : p^k <= n+h := eq.le.trans (mem_Ioc.mp u.1).2
    have kmax : k <= Nat.log 2 Y :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans (up.trans top))
    have pmax := (Nat.le_self_pow pos.ne' p).trans up
    apply mem_biUnion.mpr
    refine Exists.intro k (And.intro (mem_Icc.mpr (And.intro big kmax)) ?_)
    apply mem_image.mpr
    refine Exists.intro p (And.intro (mem_filter.mpr (And.intro
      (mem_Icc.mpr (And.intro hp.one_le pmax)) ?_)) eq)
    rw [eq]
    exact u.1
  have e : exps.card <= Nat.log 2 Y := by unfold exps; rw [Nat.card_Icc]; omega
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul exps powers _ fun k hk =>
    card_image_le.trans (bases_card n h k (mem_Icc.mp hk).1)).trans
    (Nat.mul_le_mul_right _ e))

private theorem proper_sum (q a n h : Nat) :
    psiClass q a n h - theta q a n h = (proper q a n h).sum vonMangoldt := by
  rw [psiClass, theta, proper, sum_filter, sum_filter, <- sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  have he : Nat.ModEq q m a <-> (a : ZMod q) = m :=
    (ZMod.natCast_eq_natCast_iff m a q).symm.trans eq_comm
  by_cases pm : m.Prime
  . simp [pm, he, ArithmeticFunction.vonMangoldt_apply_prime pm]
  . by_cases pp : IsPrimePow m
    . simp [pm, pp]
    . simp [pm, pp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr pp]

private theorem logCount (Y : Nat) (hy : 1 <= Y) :
    (Nat.log 2 Y : Real) <= 2 * Real.log Y := by
  have a := Real.natLog_le_logb Y 2
  rw [Real.logb, Nat.cast_ofNat] at a
  apply a.trans
  have lp := Real.log_pos (by norm_num : (1 : Real) < 2)
  field_simp
  have h := Real.log_nonneg (show 1 <= (Y : Real) by exact_mod_cast hy)
  nlinarith only [h, Real.log_two_gt_d9]

/-- The pointwise correction from removing higher powers, for every length. -/
theorem full_power_correction (q a : Nat) {n h X : Nat}
    (hX : 5 <= X) (hp : 1 <= h) (top : n+h <= 5*X) :
    (psiClass q a n h - theta q a n h)^2 <= 256 * h * Real.log X ^ 4 := by
  have big : (5 : Real) <= X := by exact_mod_cast hX
  have log0 := Real.log_nonneg (by linarith : (1 : Real) <= X)
  have log5 := Real.log_nonneg (by linarith : (1 : Real) <= 5*X)
  have log2 : Real.log (5*X) <= 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num : (0 : Real) < 5) big]
  have count : ((proper q a n h).card : Real) <=
      (2 * Real.log (5*X)) * (2 * Real.sqrt h) := by
    have e : (Nat.log 2 (5*X) : Real) <= 2 * Real.log (5*X) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using logCount (5*X) (by omega)
    have d : (Nat.sqrt h : Real) + 1 <= 2 * Real.sqrt h := by
      have r : (1 : Real) <= Real.sqrt h := by
        simpa using Real.sqrt_le_sqrt (show (1 : Real) <= h by exact_mod_cast hp)
      linarith only [r, Real.nat_sqrt_le_real_sqrt (a := h)]
    refine le_trans (Nat.cast_le.mpr (proper_card q a top)) ?_
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul e d (by positivity) (by positivity)
  have bound : (proper q a n h).sum vonMangoldt <=
      ((proper q a n h).card : Real) * Real.log (5*X) := by
    rw [<- nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro m hm
    have b := mem_Ioc.mp (mem_filter.mp hm).1
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast b.2.trans top))
  rw [proper_sum]
  have nonneg : 0 <= (proper q a n h).sum vonMangoldt :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  calc
    _ <= (((proper q a n h).card : Real) * Real.log (5*X))^2 := by gcongr
    _ <= ((2 * Real.log (5*X)) * (2 * Real.sqrt h) * Real.log (5*X))^2 := by gcongr
    _ <= ((2 * (2 * Real.log X)) * (2 * Real.sqrt h) * (2 * Real.log X))^2 := by gcongr
    _ = 256 * (Real.sqrt h)^2 * Real.log X ^ 4 := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)]

end Young.PrimeOrders.Primes
