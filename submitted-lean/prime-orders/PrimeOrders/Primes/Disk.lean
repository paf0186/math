import PrimeOrders.Primes.Smoothing
import TauCeti.Analysis.Complex.LocalLogDeriv
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.PrimeFactors.Bounds

/- Equation (13) of the primes paper. We apply the disk estimates to
   the entire L-function. In the principal case this differs from F
   by a factor s+1, which has no zero on the disk. The extra power
   of the height in the growth bound is harmless after taking logs. -/

open Complex Metric DirichletCharacter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

/-- List each point of a nonnegative divisor as many times as its order.
    The same list works for every evaluation point. -/
private theorem disk_multiset (D : Complex -> Int) (hf : (Function.support D).Finite)
    (hn : forall z, 0 <= D z) :
    Exists fun Z : Multiset Complex =>
      (Z.card : Int) = finsum D /\
      (forall z, Membership.mem Z z -> Ne (D z) 0) /\
      forall s : Complex, (Z.map fun z => 1/(s-z)).sum =
        finsum (fun z => (D z : Complex)/(s-z)) := by
  let S := hf.toFinset
  let Z := S.val.bind fun z => Multiset.replicate (D z).toNat z
  refine Exists.intro Z (And.intro ?card (And.intro ?support ?sum))
  case card =>
    have hcard : Z.card = S.sum (fun z => (D z).toNat) := by
      simp only [Z, Multiset.card_bind, Function.comp_def, Multiset.card_replicate, Finset.sum]
    rw [hcard, Nat.cast_sum, finsum_eq_sum D hf]
    exact Finset.sum_congr rfl fun z _ => Int.toNat_of_nonneg (hn z)
  case support =>
    intro z hz
    refine (Multiset.mem_bind.mp hz).elim fun w hw => ?_
    rw [Multiset.eq_of_mem_replicate hw.2]
    exact hf.mem_toFinset.mp hw.1
  case sum =>
    intro s
    have hs : Set.Subset (Function.support (fun z => (D z : Complex)/(s-z))) S := by
      intro z hz
      exact hf.mem_toFinset.mpr fun he => hz (by simp [he])
    rw [finsum_eq_sum_of_support_subset _ hs]
    unfold Z
    rw [Multiset.map_bind, Multiset.sum_bind]
    change S.sum _ = _
    apply Finset.sum_congr rfl
    intro z _
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
      <- Int.cast_natCast, Int.toNat_of_nonneg (hn z), mul_one_div]

private def diskCenter (t : Real) : Complex := 2 + (t : Complex) * I

private theorem disk_segment {s : Complex} {t : Real} (hl : 1/2 < s.re)
    (hu : s.re <= 3/4) (ht : |s.im - t| <= 1) :
    Norm.norm (s - diskCenter t) <= 181/100 := by
  have ha : (s.re - 2)^2 <= (3/2 : Real)^2 := sq_le_sq' (by linarith) (by linarith)
  have hb : (s.im - t)^2 <= 1 := by
    simpa using (sq_le_sq.mpr (by simpa using ht : |s.im - t| <= |(1 : Real)|))
  rw [<- abs_of_nonneg (norm_nonneg (s - diskCenter t)),
    <- abs_of_pos (by norm_num : (0 : Real) < 181/100), <- sq_le_sq]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [diskCenter]
  nlinarith

variable {q : Nat} [NeZero q]

private theorem disk_nonzero (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    {s : Complex} (hs : 1/2 < s.re) : Ne (chi.entireLFunction s) 0 := by
  by_cases h : chi = 1
  case neg =>
    rw [entireLFunction_of_ne_one h]
    exact g q hq chi s hs (Or.inl h)
  subst chi
  by_cases h1 : s = 1
  case pos =>
    exact entireLFunction_ne_zero_of_one_le_re _ (by simp [h1])
  rw [entireLFunction_one_apply h1]
  exact mul_ne_zero (sub_ne_zero.mpr h1) (g q hq 1 s hs (Or.inr h1))

private theorem disk_lower (chi : DirichletCharacter Complex q) (t : Real) :
    1/2 <= Norm.norm (chi.entireLFunction (diskCenter t)) := by
  have hc : (diskCenter t).re = 2 := by simp [diskCenter]
  have h1 := re_le_norm (diskCenter t - 1)
  rw [sub_re, hc, one_re] at h1
  have h := chi.min_one_norm_sub_one_div_le_norm_entireLFunction
    (s := diskCenter t) (by rw [hc]; norm_num)
  rw [hc, min_eq_left (by linarith)] at h
  norm_num at h
  exact h

private theorem disk_upper (chi : DirichletCharacter Complex q) {s : Complex}
    {Y : Real} (hY : 3 <= Y) (hs : 1/20 <= s.re) (hb : Norm.norm s <= 2*Y) :
    Norm.norm (chi.entireLFunction s) <= (q : Real) * (128*Y^2) := by
  have hp : 0 < s.re := by linarith
  have hd : Norm.norm s / s.re <= 40*Y := by
    refine (div_le_div_of_nonneg_left (norm_nonneg s) (by norm_num) hs).trans ?_
    linarith
  by_cases h : chi = 1
  case neg =>
    rw [entireLFunction_of_ne_one h]
    refine (chi.norm_LFunction_le_level_mul_norm_div_re h hp).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  subst chi
  by_cases h1 : s = 1
  case pos =>
    subst s
    rw [entireLFunction_one]
    simp only [Function.update_self]
    have hprod := TauCeti.norm_prod_primeFactors_one_sub_cpow_neg_le
      (N := q) (s := 1) (by simp)
    simp only [Complex.cpow_neg_one] at hprod
    exact hprod.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith))
  have hsub : Norm.norm (s-1) <= 3*Y := by
    linarith [norm_sub_le s 1, (show Norm.norm (1 : Complex) = 1 by simp)]
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  rw [entireLFunction_one_apply h1, norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (norm_LFunction_le (1 : DirichletCharacter Complex q) hp (Or.inl h1)) hpos.le).trans ?_
  calc
    _ = (q : Real) * (1 + Norm.norm (s-1) * (1 + Norm.norm s / s.re)) := by
      field_simp
      ring
    _ <= (q : Real) * (1 + 3*Y * (1 + 40*Y)) := by gcongr
    _ <= _ := mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)

/-- The upper bound relative to the center value. The ninth power
    absorbs all numerical constants since the base is at least three. -/
private theorem disk_relative (chi : DirichletCharacter Complex q) (t : Real) :
    forall w : Complex, Membership.mem (sphere (diskCenter t) (39/20)) w ->
      Norm.norm (chi.entireLFunction w) <=
        ((q : Real)*(3+|t|))^9 * Norm.norm (chi.entireLFunction (diskCenter t)) := by
  intro w hw
  have hw' := mem_sphere_iff_norm.mp hw
  have hc : (diskCenter t).re = 2 := by simp [diskCenter]
  have hr : 1/20 <= w.re := by
    have h := (abs_le.mp (abs_re_le_norm (w - diskCenter t))).1
    rw [sub_re, hc, hw'] at h
    linarith
  have hcn : Norm.norm (diskCenter t) <= 2 + |t| := by
    refine norm_add_le_of_le (by norm_num : Norm.norm (2 : Complex) <= 2) ?_
    simp [Complex.norm_real]
  have hb : Norm.norm w <= 2 * (3 + |t|) := by
    linarith [norm_le_norm_sub_add w (diskCenter t), abs_nonneg t]
  let T := (q : Real) * (3 + |t|)
  have hq : (1 : Real) <= q := Nat.one_le_cast.mpr NeZero.one_le
  have hY : 3 <= 3 + |t| := by linarith [abs_nonneg t]
  have hYT : 3 + |t| <= T := le_mul_of_one_le_left (by positivity) hq
  have hqT : (q : Real) <= T := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have hT := hY.trans hYT
  have h6 : 256 <= T^6 :=
    (by norm_num : (256 : Real) <= 3^6).trans (by gcongr)
  calc
    _ <= (q : Real) * (128*(3+|t|)^2) := disk_upper chi hY hr hb
    _ <= T * (128*T^2) := by gcongr
    _ = T^3 * 256 * (1/2) := by ring
    _ <= T^3 * T^6 * Norm.norm (chi.entireLFunction (diskCenter t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h6 (by positivity)) (disk_lower chi t)
        (by norm_num) (by positivity)
    _ = _ := by rw [<- pow_add]

/-- Undo the pole removal. Only the principal character contributes,
    and the segment stays at distance at least 1/4 from one. -/
private theorem disk_correction (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    {s : Complex} (hl : 1/2 < s.re) (hu : s.re <= 3/4) :
    Norm.norm (mangoldtSeries chi s + logDeriv chi.entireLFunction s) <= 4 := by
  rw [mangoldtSeries, neg_div, <- logDeriv_apply]
  by_cases h : chi = 1
  case neg =>
    rw [entireLFunction_of_ne_one h, neg_add_cancel, norm_zero]
    norm_num
  subst chi
  have hsep : 1/4 <= Norm.norm (s-1) := by
    have h := (abs_le.mp (abs_re_le_norm (s-1))).1
    rw [sub_re, one_re] at h
    linarith
  have h1 : Ne s 1 := by
    intro he
    norm_num [he] at hsep
  let psi : DirichletCharacter Complex q := 1
  have heq : Filter.EventuallyEq (nhds s) psi.entireLFunction
      (fun z => (z-1) * psi.LFunction z) := by
    filter_upwards [isOpen_ne.mem_nhds h1] with z hz
    exact entireLFunction_one_apply hz
  have hd : logDeriv psi.entireLFunction s =
      logDeriv (fun z : Complex => z-1) s + logDeriv psi.LFunction s := by
    rw [<- logDeriv_fun_mul s (f := fun z : Complex => z-1) (sub_ne_zero.mpr h1)
      (g q hq psi s hl (Or.inr h1)) (differentiableAt_id.sub_const _)
      (psi.differentiableAt_LFunction s (Or.inl h1))]
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  change Norm.norm (-logDeriv psi.LFunction s + logDeriv psi.entireLFunction s) <= 4
  rw [hd, add_comm _ (logDeriv psi.LFunction s), neg_add_cancel_left, logDeriv_apply,
    ((hasDerivAt_id' s).sub_const 1).deriv, norm_div, norm_one]
  exact (one_div_le_one_div_of_le (by norm_num) hsep).trans (by norm_num)

/-- Equation (13), with a single multiset for the whole segment at height k. -/
theorem local_poles (g : G) : LocalPoles := by
  refine (TauCeti.exists_norm_logDeriv_sub_finsum_divisor_le
    (by norm_num : (181/100 : Real) < 19/10)
    (by norm_num : (19/10 : Real) < 39/20)).elim fun A hA => ?_
  let d := Real.log ((39/20)/(19/10))
  have hd : 0 < d := Real.log_pos (by norm_num)
  refine Exists.intro (9/d + 9*|A| + 4) (And.intro (by positivity) ?_)
  intro q inst hq chi k
  let c := diskCenter k
  let T := (q : Real) * (3 + |(k : Real)|)
  have hT : 3 <= T :=
    (by linarith [abs_nonneg (k : Real)] : 3 <= 3 + |(k : Real)|).trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr NeZero.one_le))
  have hL : 1 <= Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 <= Real.log T := by linarith
  have ha : AnalyticOnNhd Complex chi.entireLFunction (closedBall c (39/20)) :=
    fun w _ => chi.analyticAt_entireLFunction w
  have hc : Ne (chi.entireLFunction c) 0 :=
    chi.entireLFunction_ne_zero_of_one_le_re (by norm_num [c, diskCenter])
  have hm := disk_relative chi k
  let D := MeromorphicOn.divisor chi.entireLFunction (closedBall c (19/10))
  have hn : forall z, 0 <= D z :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (ha.mono (closedBall_subset_closedBall (by norm_num : (19/10 : Real) <= 39/20)))
  refine (disk_multiset D (D.finiteSupport (isCompact_closedBall _ _)) hn).elim fun Z hZ => ?_
  refine Exists.intro Z (And.intro ?count (And.intro ?location ?bound))
  case count =>
    have h := ha.sum_divisor_le_log_div_log (by norm_num : (0 : Real) < 19/10)
      (by norm_num) hc hm
    change ((finsum D : Int) : Real) <= Real.log (T^9)/d at h
    rw [<- hZ.1, Int.cast_natCast, Real.log_pow] at h
    refine h.trans ?_
    calc
      _ = 9/d * Real.log T := by push_cast; ring
      _ <= _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A]) hL0
  case location =>
    intro z hz
    apply le_of_not_gt
    intro h
    exact hZ.2.1 z hz ((chi.analyticAt_entireLFunction z).divisor_apply_eq_zero
      (disk_nonzero g hq chi h))
  case bound =>
    intro s hl hu ht
    have h := hA ha hm hc (disk_segment hl hu ht) (disk_nonzero g hq chi hl)
    let P := (Z.map fun z => 1/(s-z)).sum
    have hrem : Norm.norm (logDeriv chi.entireLFunction s - P) <=
        9 * |A| * Real.log T := by
      unfold P
      rw [hZ.2.2 s]
      refine h.trans ?_
      change A * Real.log (T^9) <= _
      rw [Real.log_pow]
      push_cast
      linarith [mul_le_mul_of_nonneg_right (le_abs_self A) hL0]
    change Norm.norm (mangoldtSeries chi s + P) <= (9/d + 9*|A| + 4) * Real.log T
    rw [show mangoldtSeries chi s + P =
      (mangoldtSeries chi s + logDeriv chi.entireLFunction s) -
        (logDeriv chi.entireLFunction s - P) by abel]
    refine (norm_sub_le_of_le (disk_correction g hq chi hl hu) hrem).trans ?_
    linarith [mul_nonneg (by positivity : 0 <= 9/d) hL0]

end Young.PrimeOrders.Primes
