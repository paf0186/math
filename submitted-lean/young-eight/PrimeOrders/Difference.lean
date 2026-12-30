import PrimeOrders.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
noncomputable section
namespace Young.PrimeOrders
open PerronShift

private theorem power_integral {s : Complex} (hs : 0 < s.re)
    {x h : Real} (hx : 0 < x) (hh : 0 < h) :
    integral (volume.restrict (Set.Ioc 0 h))
      (fun v : Real => ((x+v : Real) : Complex) ^ s / ((x+v : Real) : Complex)) =
      (((x+h : Real) : Complex) ^ s - (x : Complex) ^ s) / s := by
  let f := fun u : Real => (u : Complex) ^ (s-1)
  have he : Set.EqOn (fun v : Real =>
      ((x+v : Real) : Complex) ^ s / ((x+v : Real) : Complex))
      (fun v => f (x+v)) (Set.Ioc 0 h) := by
    intro v hv
    have hp : 0 < x+v := add_pos hx hv.1
    simp only [f, Complex.cpow_sub s 1 (Complex.ofReal_ne_zero.mpr hp.ne'),
      Complex.cpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioc he, <- intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_comp_add_left f x, add_zero]
  have hl : -1 < (s-1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  unfold f
  rw [integral_cpow (.inl hl), sub_add_cancel]

private theorem integrable_wave {X : Nat} {f : Real -> Complex} (hf : Continuous f)
    {x : Real} (hx : 0 < x) :
    Integrable (fun t => f t * (x : Complex) ^ line X t) (band X) :=
  (hf.mul ((lineContinuous X).const_cpow
    (.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).integrableOn_Ioc

private theorem wave_swap (X : Nat) {f : Real -> Complex} (hf : Continuous f)
    {x h : Real} (hx : 0 < x) :
    integral (volume.restrict (Set.Ioc 0 h))
      (fun v : Real => wave X f (x+v) / ((x+v : Real) : Complex)) =
    integral (band X) (fun t =>
      f t * integral (volume.restrict (Set.Ioc 0 h))
        (fun v : Real => ((x+v : Real) : Complex) ^ line X t /
          ((x+v : Real) : Complex))) := by
  let F := fun v t : Real => f t * ((x+v : Real) : Complex) ^ line X t /
    ((x+v : Real) : Complex)
  let K := Set.prod (Set.Icc (0 : Real) h) (Set.Icc (-(X : Real)) (X : Real))
  have hp (p : Prod Real Real) (hp : Membership.mem K p) : 0 < x+p.1 :=
    add_pos_of_pos_of_nonneg hx hp.1.1
  have hc : ContinuousOn (Function.uncurry F) K := by
    have hz : ContinuousOn (fun p : Prod Real Real => ((x+p.1 : Real) : Complex)) K :=
      by fun_prop
    exact ((hf.comp continuous_snd).continuousOn.mul
      (hz.cpow ((lineContinuous X).comp continuous_snd).continuousOn
        (fun p h => Complex.ofReal_mem_slitPlane.mpr (hp p h)))).div hz
          (fun p h => Complex.ofReal_ne_zero.mpr (hp p h).ne')
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc 0 h)).prod (band X)) := by
    rw [band, Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  let : SFinite (band X) := by unfold band; infer_instance
  have hswap := integral_integral_swap hi
  dsimp only [F] at hswap
  simp only [wave, <- integral_div, <- integral_const_mul, <- mul_div_assoc]
  exact hswap

/-- Integrating the wave against dx/x divides its weight by the line parameter. -/
theorem wave_integral {X : Nat} (hX : 4 <= Real.log X) {f : Real -> Complex}
    (hf : Continuous f) {x h : Real} (hx : 0 < x) (hh : 0 < h) :
    integral (volume.restrict (Set.Ioc 0 h))
      (fun v : Real => wave X f (x+v) / ((x+v : Real) : Complex)) =
      wave X (fun t => f t / line X t) (x+h) -
        wave X (fun t => f t / line X t) x := by
  have hcont : Continuous (fun t => f t / line X t) := hf.div (lineContinuous X) (line_ne hX)
  rw [wave_swap X hf hx, wave, wave, <- integral_sub
    (integrable_wave hcont (add_pos hx hh)) (integrable_wave hcont hx)]
  congr 1
  funext t
  have ht : 0 < (line X t).re := by linarith [line_re_pos hX t]
  rw [power_integral ht hx hh]
  ring

private theorem split_vertical {X q : Nat} [NeZero q] (hX : 4 <= Real.log X)
    {chi : DirichletCharacter Complex q} {U : Real} (hu : 0 < U)
    (hw : Continuous (weight X U chi)) (y : Nat) (hy : 0 < y) :
    vertical X chi y = wave X (weight X U chi) y + (U : Complex) *
      wave X (fun t => weight X U chi t / line X t) y := by
  have hyr : 0 < (y : Real) := by exact_mod_cast hy
  have hc : Continuous (fun t => weight X U chi t / line X t) :=
    hw.div (lineContinuous X) (line_ne hX)
  have hi := integrable_wave (X := X) hc hyr
  rw [wave, wave, <- integral_const_mul,
    <- integral_add (integrable_wave hw hyr) (hi.const_mul (U : Complex))]
  unfold vertical band
  congr 1
  funext t
  have hs := line_ne hX t
  have hsU := shifted_ne hX hu t
  simp only [weight, Complex.ofReal_natCast]
  field_simp

/-- Both endpoints and the integral between them use the same weight. -/
theorem difference (g : G) : Difference := by
  intro X hX q _ hq chi U hu n h hn hh
  have hw := g.continuous_weight hX hq chi hu
  have hnr : 0 < (n : Real) := by exact_mod_cast hn
  have hhr : 0 < (h : Real) := by exact_mod_cast hh
  dsimp only
  rw [wave_integral hX hw hnr hhr,
    split_vertical hX hu hw (n+h) (by omega), split_vertical hX hu hw n hn,
    Nat.cast_add]
  ring

end Young.PrimeOrders
