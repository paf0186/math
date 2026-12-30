import PrimeOrders.Primes.Smoothing
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.Topology.Instances.Real.TSupport

/- On vertical lines, differentiation inserts a factor i log y.
   We keep one extra power of decay for the contour integral. -/
open Filter MeasureTheory
noncomputable section
namespace Young.PrimeOrders.Primes.Mellin

def liftWeight (w : Real -> Real) (y : Real) : Complex := w y

def logWeight (f : Real -> Complex) (y : Real) : Complex :=
  SMul.smul (Real.log y) (f y)

def Test (w : Real -> Real) (f : Real -> Complex) : Prop :=
  ContDiffOn Real (3 : Nat) f (Set.Ioi 0) /\ Set.Subset (tsupport f) (tsupport w)

variable {w : Real -> Real} {f : Real -> Complex}

theorem lift_test (hw : Weight w) : Test w (liftWeight w) := by
  refine And.intro (Complex.ofRealCLM.contDiff.comp (hw.1 3)).contDiffOn ?_
  apply closure_mono
  intro y hy h
  exact hy (by simp [liftWeight, h])

theorem Test.log (hf : Test w f) : Test w (logWeight f) := by
  have h : ContDiffOn Real (3 : Nat) Real.log (Set.Ioi 0) :=
    Real.contDiffOn_log.mono fun _ hy => (Set.mem_Ioi.mp hy).ne'
  exact And.intro (h.smul hf.1)
    (Set.Subset.trans (tsupport_smul_subset_right (f := Real.log) (g := f)) hf.2)

theorem Test.compact (hf : Test w f) (hw : Weight w) :
    IsCompact (min (tsupport f) (Set.Ioi 0)) := by
  have hp : Set.Subset (tsupport f) (Set.Ioi 0) := by
    intro y hy
    exact lt_trans (by norm_num : (0 : Real) < 1/2) (hw.2.2.1 y (hf.2 hy)).1
  rw [Set.inter_eq_self_of_subset_left hp]
  exact IsCompact.of_isClosed_subset hw.2.1 (isClosed_tsupport _) hf.2

theorem Test.local_integrable (hf : Test w f) :
    LocallyIntegrableOn f (Set.Ioi 0) :=
  hf.1.continuousOn.locallyIntegrableOn measurableSet_Ioi

theorem entire (hw : Weight w) : Differentiable Complex (mellin (liftWeight w)) :=
  ((lift_test hw).compact hw).differentiable_mellin_of_tsupport_inter_Ioi

theorem at_one (hw : Weight w) : mellin (liftWeight w) 1 = 1 := by
  simp only [mellin, sub_self, Complex.cpow_zero, one_smul, liftWeight]
  rw [integral_complex_ofReal, setIntegral_eq_integral_of_forall_compl_eq_zero, hw.2.2.2.2,
    Complex.ofReal_one]
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro he
  exact hy (lt_trans (by norm_num : (0 : Real) < 1/2) (hw.2.2.1 y he).1)

theorem transform_eq (w : Real -> Real) (b : Real) :
    transform w b = fun t => mellin (liftWeight w) (verticalPoint b t) := by
  funext t
  simp only [transform, mellin, smul_eq_mul, liftWeight, mul_comm]

theorem Test.line_deriv (hf : Test w f) (hw : Weight w) (b t : Real) :
    HasDerivAt (fun u => mellin f (verticalPoint b u))
      (mellin (logWeight f) (verticalPoint b t) * Complex.I) t := by
  let s := verticalPoint b t
  have hc := hf.compact hw
  have hd : HasDerivAt (mellin f) (mellin (logWeight f) s) s :=
    (mellin_hasDerivAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) hf.local_integrable
      (hc.eventuallyEq_zero_atTop_of_tsupport_inter_Ioi.trans_isBigO
        (Asymptotics.isBigO_zero _ _)) (by linarith)
      (hc.eventuallyEq_zero_nhdsGT_of_tsupport_inter_Ioi.trans_isBigO
        (Asymptotics.isBigO_zero _ _)) (by linarith)).2
  have hv : HasDerivAt (verticalPoint b) Complex.I t := by
    exact (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
      (b : Complex)).congr_deriv (by simp)
  exact hd.comp t hv

theorem Test.strip (hf : Test w f) (hw : Weight w) :
    Exists fun C : Real => 0 < C /\ forall b t : Real, 1/2 <= b -> b <= 2 ->
      Norm.norm (mellin f (verticalPoint b t)) <= C / (1 + |t|)^3 := by
  refine (TauCeti.exists_one_add_abs_im_pow_mul_norm_mellin_le
    (N := 3) hf.1 (hf.compact hw) (K := Set.Icc (1/2) 2) isCompact_Icc).elim ?_
  intro C hh
  have hc := hh.1
  have h := hh.2
  refine Exists.intro C (And.intro hc ?_)
  intro b t hb hb'
  have hbt := h (verticalPoint b t) (by simpa [verticalPoint] using And.intro hb hb')
  simp only [verticalPoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
    zero_add] at hbt
  calc
    _ = (1 + |t|)^3 * Norm.norm (mellin f (verticalPoint b t)) / (1 + |t|)^3 := by
      field_simp
    _ <= _ := div_le_div_of_nonneg_right hbt (by positivity)

theorem decay (hw : Weight w) :
    Exists fun A : Real => 0 < A /\ forall b : Real, 1/2 <= b -> b <= 2 ->
      Decay A (transform w b) := by
  have hf := lift_test hw
  refine (hf.strip hw).elim ?_
  intro C hC
  have hc := hC.1
  have h := hC.2
  refine (hf.log.strip hw).elim ?_
  intro D hD
  have hd := hD.1
  have h' := hD.2
  refine (hf.log.log.strip hw).elim ?_
  intro E hE
  have he := hE.1
  have h'' := hE.2
  refine Exists.intro (C+D+E) (And.intro (by positivity) ?_)
  intro b hb hb'
  rw [transform_eq]
  constructor
  next =>
    have hv : ContDiff Real 2 (verticalPoint b) :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact ((entire hw).contDiff.restrict_scalars Real).comp hv
  intro t
  have hder : deriv (fun u => mellin (liftWeight w) (verticalPoint b u)) =
      fun u => mellin (logWeight (liftWeight w)) (verticalPoint b u) * Complex.I :=
    funext fun u => (hf.line_deriv hw b u).deriv
  rw [hder, ((hf.log.line_deriv hw b t).mul_const Complex.I).deriv]
  simp only [norm_mul, Complex.norm_I, mul_one]
  have hbnd (B : Real) (hB : B <= C+D+E) : B / (1 + |t|)^3 <= (C+D+E) / (1 + |t|)^2 := by
    refine (div_le_div_of_nonneg_right hB (by positivity : 0 <= (1 + |t|)^3)).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ _ 2]
    exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (abs_nonneg t))
  exact And.intro ((h b t hb hb').trans (hbnd C (by linarith)))
    (And.intro ((h' b t hb hb').trans (hbnd D (by linarith)))
      ((h'' b t hb hb').trans (hbnd E (by linarith))))

end Young.PrimeOrders.Primes.Mellin
