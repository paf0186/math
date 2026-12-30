import PrimeOrders.LogDerivativeDisk
import WithBV.ShortKhale.LogDerivStrip

/- The logarithmic derivative bound. The local partial fraction
   bound and the count of nearby zeros include multiplicities. -/

open ShortKhale BombieriVinogradov.SiegelWalfisz
namespace Young.PrimeOrders

private theorem enlarge {x d : Real} (hx : 0 <= x) (hd : 0 < d) (hd' : d <= 1) :
    x <= x / d := by
  simpa using div_le_div_of_nonneg_left hx hd hd'

/-- For a nonprincipal character the estimate loses only one power of d. -/
theorem G.nonprincipal_bound (g : G) :
    Exists fun C : Real => And (0 < C) (forall (q : Nat) [NeZero q], Dyadic q ->
      forall (chi : DirichletCharacter Complex q), Ne chi 1 ->
      forall d : Real, 0 < d -> d <= 1 -> forall s : Complex,
      1/2+d <= s.re -> s.re <= 2 ->
      Norm.norm (logDeriv chi.LFunction s) <= C * Real.log (q*(3+|s.im|)) / d) := by
  refine local_logDeriv_all.elim fun A ha =>
    exists_ncard_zeroHeightWindow_le.elim fun B hb => ?_
  have ap := ha.1
  have bp := hb.1
  refine Exists.intro (3 + A + B) (And.intro (by positivity) ?_)
  intro q inst hq chi hchi d hd hd' s hlo hhi
  have : NeZero chi.conductor := NeZero.mk chi.conductor_ne_zero
  let psi := chi.primitiveCharacter
  have hn : Ne psi 1 :=
    BombieriVinogradov.DirichletCharacter.primitiveCharacter_ne_one_of_ne_one chi hchi
  have hp := chi.primitiveCharacter_isPrimitive
  have hc := BombieriVinogradov.DirichletCharacter.three_le_conductor_of_ne_one chi hchi
  have hne : forall z : Complex, 1/2 < z.re -> Ne (psi.LFunction z) 0 := by
    intro z hz heq
    apply g q hq chi z hz (Or.inl hchi)
    rw [LFunction_eq_primitive_mul_levelCorrection chi hchi, heq, zero_mul]
  have hs := hne s (by linarith)
  have hsep : forall p : SymmetricCompletedZeroIndex psi,
      |s.im - (symmetricCompletedZeroValue p).im| < 1 ->
      d <= s.re - (symmetricCompletedZeroValue p).re := by
    intro p _
    have h : (symmetricCompletedZeroValue p).re <= 1/2 := by
      apply le_of_not_gt
      intro hr
      exact ne_symmetricCompletedZeroValue_of_LFunction_ne_zero hn (hne _ hr) p rfl
    linarith
  have hcCount := hb.2 hc hn hp s.im
  have near := (near_sum_le hcCount.1 hd hsep).trans
    (div_le_div_of_nonneg_right hcCount.2 hd.le)
  have rest := ha.2 hc hn hp (s := s) (by linarith) hhi hs
  have primitive := (norm_le_norm_sub_add _ _).trans (add_le_add rest near)
  have level := levelCorrection_half chi hchi (s := s) (by linarith) hs
  have total := (norm_le_norm_sub_add _ _).trans (add_le_add level primitive)
  let L := Real.log (q*(3+|s.im|))
  have hqpos : 0 < (q : Real) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : L = Real.log q + Real.log (3+|s.im|) := Real.log_mul hqpos.ne' (by positivity)
  have hqL : Real.log q <= L := by
    rw [hL]
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith [abs_nonneg s.im]))
  have h0 := (Real.log_natCast_nonneg q).trans hqL
  have hcond : Real.log chi.conductor + Real.log (|s.im| + 2) <= L := by
    rw [hL]
    refine add_le_add ?_ (Real.log_le_log (by positivity) (by linarith))
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < chi.conductor))
    exact_mod_cast BombieriVinogradov.DirichletCharacter.conductor_le_level chi
  refine total.trans ?_
  calc
    _ <= 3*L + (A*L + B*L/d) := by gcongr
    _ <= 3*L/d + (A*L/d + B*L/d) :=
      add_le_add (enlarge (by positivity) hd hd')
        (add_le_add (enlarge (by positivity) hd hd') le_rfl)
    _ = (3 + A + B) * L / d := by ring

private theorem principal_correction (q : Nat) [NeZero q] {s : Complex}
    (hs : 1/2 <= s.re) (hn : Ne s 1) (hz : Ne (riemannZeta s) 0) :
    Norm.norm (logDeriv (1 : DirichletCharacter Complex q).LFunction s) <=
      3 * Real.log q + Norm.norm (logDeriv riemannZeta s) := by
  rw [logDeriv_trivChar_eq q hn hs hz]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ <= q.primeFactors.sum (fun p => 3 * Real.log p) :=
      Finset.sum_le_sum fun p hp =>
        norm_logDeriv_euler_le (Nat.prime_of_mem_primeFactors hp) hs
    _ = 3 * q.primeFactors.sum (fun p => Real.log p) := (Finset.mul_sum _ _ _).symm
    _ <= 3 * Real.log q := mul_le_mul_of_nonneg_left (sum_log_primeFactors_le_log q) (by norm_num)

/-- The logarithmic derivative on the shifted line and the horizontal
    segments of the Perron contour, for all characters of dyadic modulus. -/
theorem logDerivative (g : G) : LogDerivativeBound := by
  refine g.nonprincipal_bound.elim fun A ha => g.zeta_bound.elim fun B hb => ?_
  have ap := ha.1
  have bp := hb.1
  refine Exists.intro (A + (3 + B)) (And.intro (by positivity) ?_)
  intro q inst hq chi d hd hd' s hlo hhi hsep
  have hqpos : 0 < (q : Real) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let L := Real.log (q*(3+|s.im|))
  have hL : L = Real.log q + Real.log (3+|s.im|) := Real.log_mul hqpos.ne' (by positivity)
  have hqL : Real.log q <= L := by
    rw [hL]
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith [abs_nonneg s.im]))
  have htL : Real.log (3+|s.im|) <= L := by
    rw [hL]
    exact le_add_of_nonneg_left (Real.log_natCast_nonneg q)
  have h0 := (Real.log_natCast_nonneg q).trans hqL
  have hsq : 0 < d^2 := by positivity
  rw [mangoldtSeries, neg_div, norm_neg, <- logDeriv_apply]
  by_cases hchi : chi = 1
  case neg =>
    refine (ha.2 q hq chi hchi d hd (by linarith) s hlo hhi).trans ?_
    calc
      _ <= A * L / d^2 :=
        div_le_div_of_nonneg_left (by positivity) hsq (by nlinarith)
      _ <= (A + (3 + B)) * L / d^2 := by gcongr; linarith
  subst chi
  have hn : Ne s 1 := by
    intro h
    norm_num [h] at hsep
  have hz := g.zeta_ne (by linarith : 1/2 < s.re) hn
  refine (principal_correction q (by linarith) hn hz).trans
    ((add_le_add le_rfl (hb.2 d hd hd' s hlo hhi hsep)).trans ?_)
  calc
    _ <= 3 * L + B * L / d^2 := by gcongr
    _ <= 3 * L / d^2 + B * L / d^2 :=
      add_le_add (enlarge (by positivity) hsq (by nlinarith)) le_rfl
    _ = (3 + B) * L / d^2 := by ring
    _ <= (A + (3 + B)) * L / d^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ap.le) h0) hsq.le

end Young.PrimeOrders
