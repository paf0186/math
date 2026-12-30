import PrimeOrders.Primes.MellinDecay
import PrimeOrders.Perron
import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic

/- Fourier inversion in the logarithmic variable gives the weighted
   sum on the line of absolute convergence. -/
open Filter MeasureTheory
open BombieriVinogradov.SiegelWalfisz
noncomputable section
namespace Young.PrimeOrders.Primes.Mellin

def kernel (w : Real -> Real) (x : Real) (s : Complex) : Complex :=
  mellin (liftWeight w) s * (x : Complex)^s

def integrand {q : Nat} [NeZero q] (chi : DirichletCharacter Complex q)
    (w : Real -> Real) (x : Real) (s : Complex) : Complex :=
  mangoldtSeries chi s * kernel w x s

def lineIntegral (F : Complex -> Complex) (b : Real) : Complex :=
  (1 / (2 * (Real.pi : Complex))) * integral volume (fun t => F (verticalPoint b t))

variable {w : Real -> Real} {x : Real} {q : Nat} [NeZero q]

theorem line_continuous (b : Real) : Continuous (verticalPoint b) := by
  unfold verticalPoint
  fun_prop

theorem transform_integrable (hw : Weight w) :
    Complex.VerticalIntegrable (mellin (liftWeight w)) 2 := by
  refine (decay hw).elim ?_
  intro C h
  have hd := h.2 2 (by norm_num) le_rfl
  rw [transform_eq] at hd
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    ((entire hw).continuous.comp (line_continuous 2)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => (hd.2 t).1.trans ?_
  rw [<- div_eq_mul_inv]
  exact div_le_div_of_nonneg_left h.1.le (by positivity)
    (by nlinarith [abs_nonneg t, sq_abs t])

theorem kernel_entire (hw : Weight w) (hx : 0 < x) :
    Differentiable Complex (kernel w x) :=
  (entire hw).mul (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))

omit [NeZero q] in
theorem finite_sum (hw : Weight w) (hx : 0 < x) (chi : DirichletCharacter Complex q) :
    psiSmooth chi x w = tsum (fun n : Nat =>
      twistedMangoldtSequence chi n *
        mellinInv 2 (mellin (liftWeight w)) (n * (1 / x))) := by
  have hm := (lift_test hw).local_integrable.mellinConvergent_of_isCompact_tsupport_inter_Ioi
    ((lift_test hw).compact hw) 2
  have hc : Continuous (liftWeight w) :=
    Complex.continuous_ofReal.comp (hw.1 0).continuous
  have hi (n : Nat) (hn : 0 < n) :
      mellinInv 2 (mellin (liftWeight w)) (n * (1 / x)) = (w (n / x) : Complex) := by
    rw [<- mul_div_assoc, mul_one]
    exact mellinInv_mellin_eq _ _ (div_pos (by positivity) hx) (by simpa using hm)
      (transform_integrable hw) hc.continuousAt
  rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor x))]
  next =>
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [hi n (Finset.mem_Icc.mp hn).1, twistedMangoldtSequence, mul_comm (chi n)]
  next =>
    intro n hn
    by_cases h : n = 0
    next => simp [h, twistedMangoldtSequence]
    have hlt : Nat.floor x < n := lt_of_not_ge fun hle =>
      hn (Finset.mem_Icc.mpr (And.intro (Nat.pos_of_ne_zero h) hle))
    have hw0 : w (n/x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hy
      have hnx := Nat.lt_of_floor_lt hlt
      have hdiv : 1 <= (n : Real) / x := by field_simp; exact hnx.le
      exact (hw.2.2.1 _ hy).2.not_ge hdiv
    rw [hi n (Nat.pos_of_ne_zero h), hw0, Complex.ofReal_zero, mul_zero]

/-- The twisted Dirichlet series is absolutely convergent on the right line. -/
theorem inversion (hw : Weight w) (hx : 0 < x) (chi : DirichletCharacter Complex q) :
    psiSmooth chi x w = lineIntegral (integrand chi w x) 2 := by
  have hs : LSeriesSummable (twistedMangoldtSequence chi) ((2 : Real) : Complex) :=
    chi.LSeriesSummable_twist_vonMangoldt (by norm_num)
  rw [finite_sum hw hx chi, (TauCeti.LSeries.hasSum_mul_mellinInv
    (transform_integrable hw) hs (one_div_pos.mpr hx)).tsum_eq]
  rw [lineIntegral, mellinInv, <- Complex.coe_smul, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have hs' : 1 < (verticalPoint 2 t).re := by norm_num [verticalPoint]
  change ((1 / x : Real) : Complex)^(-verticalPoint 2 t) *
      (mellin (liftWeight w) (verticalPoint 2 t) *
        LSeries (twistedMangoldtSequence chi) (verticalPoint 2 t)) =
    integrand chi w x (verticalPoint 2 t)
  rw [one_div, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hx.le,
    Complex.cpow_neg, inv_inv, <- neg_logDeriv_LFunction_eq_LSeries chi hs',
    integrand, kernel, mangoldtSeries, neg_div, logDeriv_apply]
  ring

end Young.PrimeOrders.Primes.Mellin
