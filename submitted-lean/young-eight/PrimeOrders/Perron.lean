import PrimeOrders.Intervals
import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Optimize.Main

open Filter MeasureTheory DirichletCharacter
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

noncomputable section
namespace Young.PrimeOrders

namespace PerronShift

variable {q : Nat} [NeZero q]

/-- Remove the principal pole before taking the logarithmic derivative. -/
private theorem principalFactor (q : Nat) [NeZero q] :
    Exists fun F : Complex -> Complex =>
      And (Differentiable Complex F) (And (Ne (F 1) 0)
        (forall s : Complex, Ne s 1 -> F s = (s-1) * LFunctionTrivChar q s)) := by
  let r := q.primeFactors.prod fun p => 1 - (p : Complex) ^ (-1 : Int)
  let F := Function.update (fun s => (s-1) * LFunctionTrivChar q s) 1 r
  have hF (s : Complex) (hs : Ne s 1) : F s = (s-1) * LFunctionTrivChar q s :=
    Function.update_of_ne hs _ _
  refine Exists.intro F (And.intro ?_ (And.intro ?_ hF))
  next =>
    rw [<- differentiableOn_univ,
      <- Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (c := 1) Filter.univ_mem]
    refine And.intro (DifferentiableOn.congr
      (f := fun s => (s-1) * LFunctionTrivChar q s) ?_
      (fun s hs => hF s hs.2)) (continuousAt_update_same.mpr ?_)
    next =>
      intro s hs
      exact ((differentiableAt_id.sub_const _).mul
        (differentiableAt_LFunction _ s (.inl hs.2))).differentiableWithinAt
    next =>
      simpa only [r, zpow_neg_one] using LFunctionTrivChar_residue_one (N := q)
  next =>
    simp only [F, Function.update_self, r, zpow_neg_one]
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    simpa [sub_ne_zero] using (Nat.prime_of_mem_primeFactors hp).ne_one

/-- The possible pole has coefficient one even for imprimitive characters. -/
private theorem regularPart (g : G) (hq : Dyadic q)
    (chi : DirichletCharacter Complex q) (S : Set Complex)
    (hS : forall s, Membership.mem S s -> 1/2 < s.re) :
    Exists fun A : Complex -> Complex => And (DifferentiableOn Complex A S)
      (forall s, Membership.mem S s -> Ne s 1 ->
        -logDeriv chi.LFunction s =
          A s + (if chi = 1 then 1 else 0) / (s-1)) := by
  by_cases hchi : chi = 1
  next =>
    subst chi
    refine (principalFactor q).elim ?_
    intro F h
    have hF := h.1
    have hEq := h.2.2
    have hn (s) (hs : Membership.mem S s) : Ne (F s) 0 := by
      rcases eq_or_ne s 1 with he | he
      next =>
        rw [he]
        exact h.2.1
      next =>
        rw [hEq s he]
        exact mul_ne_zero (sub_ne_zero.mpr he) (g q hq 1 s (hS s hs) (.inr he))
    refine Exists.intro (fun s => -logDeriv F s)
      (And.intro (hF.deriv.differentiableOn.div hF.differentiableOn hn).neg ?_)
    intro s hs hs1
    have hnear : EventuallyEq (nhds s) F
        ((fun z : Complex => z - 1) * LFunctionTrivChar q) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz using hEq z hz
    have hlog := (logDeriv_congr_nhds hnear).eq_of_nhds
    rw [logDeriv_mul (f := fun z : Complex => z - 1) s (sub_ne_zero.mpr hs1)
      (g q hq 1 s (hS s hs) (.inr hs1)) (by fun_prop)
      (differentiableAt_LFunction _ _ (.inl hs1))] at hlog
    dsimp only
    rw [hlog]
    simp [logDeriv_apply]
  next =>
    have hd : Differentiable Complex chi.LFunction :=
      fun s => chi.differentiableAt_LFunction s (.inr hchi)
    refine Exists.intro (fun s => -logDeriv chi.LFunction s)
      (And.intro (hd.deriv.differentiableOn.div hd.differentiableOn
        (fun s hs => g q hq chi s (hS s hs) (.inl hchi))).neg ?_)
    intro s _ _
    simp [hchi]

theorem rectangle (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    {y : Nat} {a c T : Real}
    (ha : 1/2 < a) (ha1 : a < 1) (hc : 1 < c) (hT : 0 < T) :
    RectangleIntegral' (explicitFormulaIntegrand chi y)
      (Complex.mk a (-T)) (Complex.mk c T) = main chi y := by
  let z := Complex.mk a (-T)
  let w := Complex.mk c T
  have hr : z.re <= w.re := (ha1.trans hc).le
  have hi : z.im <= w.im := neg_le_self hT.le
  have hint : Membership.mem (nhds (1 : Complex)) (Complex.Rectangle z w) := by
    rw [rectangle_mem_nhds_iff, Set.uIoo_of_le hr, Set.uIoo_of_le hi]
    exact And.intro (And.intro ha1 hc) (And.intro (neg_lt_zero.mpr hT) hT)
  have hS (s) (hs : Membership.mem (Complex.Rectangle z w) s) : 1/2 < s.re :=
    ha.trans_le ((mem_Rect hr hi s).mp hs).1
  refine (regularPart g hq chi _ hS).elim ?_
  intro A h
  have hA := h.1
  have hlog := h.2
  let K := fun s : Complex => (y : Complex) ^ s / s
  have hK : DifferentiableOn Complex K (Complex.Rectangle z w) := by
    intro s hs
    have hs0 : Ne s 0 := by
      intro heq
      have := hS s hs
      rw [heq, Complex.zero_re] at this
      norm_num at this
    exact ((differentiableAt_id.const_cpow (.inr hs0)).div
      differentiableAt_id hs0).differentiableWithinAt
  let b : Complex := if chi = 1 then 1 else 0
  have hb : main chi y = b * K 1 := by
    simp [main, b, K, ite_mul]
  refine ResidueTheoremOnRectangleWithSimplePole hr hi hint
    ((hA.mul hK).add (((Complex.differentiableOn_dslope hint).mpr hK).const_mul b)) ?_
  intro s hs
  have hs1 : Ne s 1 := hs.2
  change logDeriv chi.LFunction s * (-K s) - main chi y / (s-1) =
    A s * K s + b * dslope K 1 s
  rw [dslope_of_ne K hs1, slope_def_field, hb, mul_neg, <- neg_mul, hlog s hs.1 hs1]
  dsimp [b]
  ring

private theorem vertical_eq (chi : DirichletCharacter Complex q) (X y : Nat) :
    vertical X chi y = explicitFormulaVerticalIntegral chi y (sigma X) X := by
  simp only [explicitFormulaVerticalIntegral, VIntegral', VIntegral, smul_eq_mul,
    intervalIntegral.integral_of_le (neg_le_self (Nat.cast_nonneg X : (0 : Real) <= X)),
    <- integral_const_mul, vertical]
  congr 1
  funext t
  simp only [amp, line, mangoldtSeries, explicitFormulaIntegrand, logDeriv_apply]
  field_simp

/-- Both horizontal sides run from left to right. -/
theorem shift (g : G) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    {X y : Nat} (hX : 0 < (X : Real)) (ha : 1/2 < sigma X)
    (ha1 : sigma X < 1) (hy : 2 < y) :
    explicitFormulaVerticalIntegral chi y (optimizedPerronLine y) X -
      main chi y - vertical X chi y =
    HIntegral' (explicitFormulaIntegrand chi y) (sigma X) (optimizedPerronLine y) X -
      HIntegral' (explicitFormulaIntegrand chi y) (sigma X) (optimizedPerronLine y) (-X) := by
  rw [<- rectangle g hq chi ha ha1 (optimizedPerronLine_gt_one hy) hX,
    vertical_eq]
  simp only [explicitFormulaVerticalIntegral, RectangleIntegral', RectangleIntegral,
    HIntegral', VIntegral', smul_eq_mul]
  ring

private theorem kernel_bound {X y : Nat} (hy : 2 < y) (hyX : y <= 5*X)
    {s : Complex} (hs : s.re <= optimizedPerronLine y) (ht : |s.im| = X) :
    Norm.norm ((y : Complex) ^ s / s) <= 15 := by
  have hX : 0 < (X : Real) := by exact_mod_cast (show 0 < X by omega)
  have hy1 : (1 : Real) <= y := by exact_mod_cast (show 1 <= y by omega)
  have hy5 : (y : Real) <= 5*X := by exact_mod_cast hyX
  have hsX : (X : Real) <= Norm.norm s := ht.ge.trans (Complex.abs_im_le_norm s)
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega : 0 < y)]
  have hs0 := hX.trans_le hsX
  refine le_trans (div_le_div_of_nonneg_right ?_ hs0.le)
    (show 15 * Norm.norm s / Norm.norm s <= 15 by field_simp; norm_num)
  calc
    (y : Real) ^ s.re <= (y : Real) ^ optimizedPerronLine y :=
      Real.rpow_le_rpow_of_exponent_le hy1 hs
    _ = (y : Real) * Real.exp 1 := rpow_optimizedPerronLine_eq hy
    _ <= (5 * (X : Real)) * 3 :=
      mul_le_mul hy5 Real.exp_one_lt_three.le (Real.exp_pos _).le (by positivity)
    _ <= 15 * Norm.norm s := by linarith

private theorem log_bound {X : Nat} (hX : 12 <= X)
    (hqX : q <= X) {C : Real} (hC : 0 < C) :
    C * Real.log ((q : Real) * (3+X)) / (1 / Real.log X)^2 <=
      3*C * Real.log X^3 := by
  have hXr : (12 : Real) <= X := by exact_mod_cast hX
  have hqr : (q : Real) <= X := by exact_mod_cast hqX
  have hq : 0 < q := NeZero.pos q
  have hlog : Real.log ((q : Real)*(3+X)) <= 3 * Real.log X := by
    calc
      _ <= Real.log ((X : Real)^3) := by
        apply Real.log_le_log (by positivity)
        rw [pow_succ, mul_comm (_ ^ 2)]
        exact mul_le_mul hqr (by nlinarith) (by positivity) (by positivity)
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
  calc
    _ <= C * (3 * Real.log X) * Real.log X^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le)
        (sq_nonneg _)
    _ = _ := by ring

private theorem horizontal {X y : Nat} (hX : 12 <= X) (hL : 4 <= Real.log X)
    (hqX : q <= X) (chi : DirichletCharacter Complex q)
    (hy : 2 < y) (hyX : y <= 5*X) {C : Real} (hC : 0 < C)
    (hD : forall s : Complex, sigma X <= s.re -> s.re <= 2 ->
      1/4 <= Norm.norm (s-1) -> Norm.norm (mangoldtSeries chi s) <=
        C * Real.log (q*(3+|s.im|)) / (1 / Real.log X)^2)
    {t : Real} (ht : |t| = X) :
    Norm.norm (HIntegral' (explicitFormulaIntegrand chi y) (sigma X)
      (optimizedPerronLine y) t) <= 90*C * Real.log X^3 := by
  have hl : 0 < Real.log X := by linarith
  have ha : 0 < sigma X := by unfold sigma; positivity
  have ha1 : sigma X < 1 := by
    unfold sigma
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : Real) < 4) hL]
  have hac := ha1.trans (optimizedPerronLine_gt_one hy)
  have hc := optimizedPerronLine_le_two hy
  have hnorm : Norm.norm (1 / (2 * (Real.pi : Complex) * Complex.I)) <= 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul]
    simp only [Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    exact one_div_le_one_div_of_le zero_lt_one (by linarith [Real.pi_gt_three])
      |>.trans (by norm_num)
  have hwidth : |optimizedPerronLine y - sigma X| <= 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hac.le)]
    linarith
  rw [HIntegral', smul_eq_mul, norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hnorm) ?_
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 3*C * Real.log X^3 * 15) ?_) ?_
  next =>
    intro u hu
    rw [Set.uIoc_of_le hac.le] at hu
    let s := (u : Complex) + (t : Complex) * Complex.I
    have hre : s.re = u := by simp [s]
    have him : |s.im| = X := by simpa [s] using ht
    have hs : s.re <= optimizedPerronLine y := hre.le.trans hu.2
    have hdist : 1/4 <= Norm.norm (s-1) := by
      apply le_trans _ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im, Complex.one_im, sub_zero, him]
      linarith [show (12 : Real) <= X by exact_mod_cast hX]
    have hA := hD s (hu.1.le.trans hre.ge) (hs.trans hc) hdist
    rw [him, mangoldtSeries, neg_div, norm_neg] at hA
    change Norm.norm (explicitFormulaIntegrand chi y s) <= _
    rw [explicitFormulaIntegrand, norm_mul, norm_neg]
    exact mul_le_mul (hA.trans (log_bound hX hqX hC)) (kernel_bound hy hyX hs him)
      (norm_nonneg _) (by positivity)
  next =>
    calc
      _ <= 3*C * Real.log X^3 * 15 * 2 :=
        mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ = _ := by ring

omit [NeZero q] in
private theorem endpoint (chi : DirichletCharacter Complex q) {y : Nat}
    (hy : 2 < y) :
    Norm.norm (psi chi y - characterChebyshevHalfSum y chi) <= Real.log y := by
  have he : psi chi y - characterChebyshevHalfSum y chi =
      (1/2 : Complex) * twistedMangoldtSequence chi y := by
    change (Finset.Icc 1 y).sum (twistedMangoldtSequence chi) - _ = _
    rw [<- Finset.sum_Ico_add_eq_sum_Icc (by omega : 1 <= y), characterChebyshevHalfSum]
    ring
  rw [he, norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) ?_
  exact (norm_twistedMangoldtSequence_le_vonMangoldt chi y).trans
    ArithmeticFunction.vonMangoldt_le_log

private theorem rightLine (chi : DirichletCharacter Complex q)
    {X y : Nat} (hX : 12 <= X) (hL : 4 <= Real.log X)
    (hy : 2 < y) (hyX : y <= 5*X) {P : Real} (hP : 0 < P)
    (h : Norm.norm (explicitFormulaVerticalIntegral chi y (optimizedPerronLine y) X -
      characterChebyshevHalfSum y chi) <=
        P * ((y : Real) * Real.log (2 * (y : Real)) ^ 2 / X)) :
    Norm.norm (psi chi y - explicitFormulaVerticalIntegral chi y (optimizedPerronLine y) X)
      <= (2+20*P) * Real.log X^3 := by
  have hXr : (12 : Real) <= X := by exact_mod_cast hX
  have hx : 0 < (X : Real) := by linarith
  have hyr : (y : Real) <= 5*X := by exact_mod_cast hyX
  have hyp : 0 < (y : Real) := by exact_mod_cast (show 0 < y by omega)
  have hlog : Real.log (2 * (y : Real)) <= 2 * Real.log X := by
    calc
      _ <= Real.log ((X : Real)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlog1 := one_le_log_two_mul hy
  have hl : Real.log X ^ 2 <= Real.log X ^ 3 := by
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have hep : Real.log y <= 2 * Real.log X^3 := by
    have := Real.log_le_log hyp (by linarith : (y : Real) <= 2 * y)
    nlinarith
  have htrunc : (y : Real) * Real.log (2 * (y : Real)) ^ 2 / X <=
      20 * Real.log X^3 := by
    calc
      _ <= (5 * X) * (2 * Real.log X)^2 / (X : Real) := by
        apply div_le_div_of_nonneg_right _ hx.le
        exact mul_le_mul hyr (by nlinarith) (sq_nonneg _) (by positivity)
      _ = 20 * Real.log X^2 := by field_simp; ring
      _ <= _ := by linarith
  rw [<- sub_sub_sub_cancel_right (psi chi y) _ (characterChebyshevHalfSum y chi)]
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add ((endpoint chi hy).trans hep)
    (h.trans (mul_le_mul_of_nonneg_left htrunc hP.le))) ?_
  exact le_of_eq (by ring)

end PerronShift

open PerronShift in
/-- The finite Perron estimate, uniformly in the endpoint and character. -/
theorem perron (g : G) (d : LogDerivativeBound) : Perron := by
  refine d.elim ?_
  intro C hC
  refine exists_norm_explicitFormulaVerticalIntegral_sub_halfSum_le_optimized.elim ?_
  intro P hP
  refine Exists.intro (2+20*P+180*C) (And.intro (by linarith [hP.1, hC.1]) ?_)
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [eventually_ge_atTop 12, hlog.eventually (eventually_ge_atTop 4)]
    with X hX hL
  change 4 <= Real.log X at hL
  intro q _ hq hqX chi y hmin hmax
  have hx : 0 < (X : Real) := by exact_mod_cast (show 0 < X by omega)
  have hy : 2 < y := by omega
  have hd : 0 < 1 / Real.log X := one_div_pos.mpr (by linarith)
  have hd' := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 4) hL
  have ha : 1/2 < sigma X := by unfold sigma; linarith
  have ha1 : sigma X < 1 := by unfold sigma; linarith
  have hA := hC.2 q hq chi _ hd hd'
  have hside (t : Real) (ht : |t| = X) :=
    horizontal hX hL hqX chi hy hmax hC.1 hA ht
  have hright := rightLine chi hX hL hy hmax hP.1 (hP.2 q chi y hy X hx)
  let V := explicitFormulaVerticalIntegral chi y (optimizedPerronLine y) X
  rw [show psi chi y - main chi y - vertical X chi y =
    psi chi y - V + (V - main chi y - vertical X chi y) by ring]
  refine le_trans (norm_add_le _ _) ?_
  have hleft : Norm.norm (V - main chi y - vertical X chi y) <=
      90*C * Real.log X^3 + 90*C * Real.log X^3 := by
    dsimp only [V]
    rw [shift g hq chi hx ha ha1 hy]
    exact le_trans (norm_sub_le _ _) (add_le_add
      (hside X (abs_of_pos hx)) (hside (-X) (by rw [abs_neg, abs_of_pos hx])))
  exact le_trans (add_le_add hright hleft) (le_of_eq (by ring))

end Young.PrimeOrders
