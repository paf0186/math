import WithBV.Siegel
import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.LevelCorrectionEulerProduct

/-! 2612.09452, Appendix A, item F, row 5. Pass from a primitive
character to a real nonprincipal character at any level. -/

open DirichletCharacter Finset BombieriVinogradov.SiegelWalfisz

namespace Young.Analytic

private lemma realValue {q : Nat} (chi : DirichletCharacter Complex q)
    (hr : chi ^ 2 = 1) (x : ZMod q) :
    ((chi x).re : Complex) = chi x := by
  by_cases h : IsUnit x
  . have hs : chi x ^ 2 = 1 := by
      rw [sq, <- MulChar.mul_apply, <- sq, hr, MulChar.one_apply h]
    rcases sq_eq_one_iff.mp hs with hp | hn
    . simp [hp]
    . simp [hn]
  . simp [MulChar.map_nonunit chi h]

private lemma correction {q : Nat} [NeZero q] (chi : DirichletCharacter Complex q)
    (hr : chi.primitiveCharacter ^ 2 = 1) :
    Exists fun f : Nat -> Real => And
      (levelCorrection chi 1 = (q.primeFactors.prod f : Real))
      (forall p : Nat, p.Prime -> 1 / 2 <= f p) := by
  refine Exists.intro (fun p => 1 - (chi.primitiveCharacter p).re / p) (And.intro ?_ ?_)
  . rw [levelCorrection, Complex.ofReal_prod]
    apply prod_congr rfl
    intro p _
    rw [levelCorrectionFactor, Complex.cpow_neg_one]
    push_cast
    rw [realValue _ hr, div_eq_mul_inv]
  . intro p hp
    have le := (Complex.re_le_norm _).trans (DirichletCharacter.norm_le_one
      chi.primitiveCharacter (p : ZMod chi.conductor))
    have h2 : (2 : Real) <= p := by exact_mod_cast hp.two_le
    have h := div_le_div_of_nonneg_right le (by linarith : (0 : Real) <= p)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : Real) < 2) h2]

/-- For large primes the factor is at least p^(-d).
At most K small primes each cost a factor of two. -/
private lemma productBound {d : Real} (hd : 0 < d) {K : Nat}
    (hK : (2 : Real) ^ (Inv.inv d) <= K) (q : Nat) [NeZero q] (f : Nat -> Real)
    (hf : forall p : Nat, p.Prime -> 1 / 2 <= f p) :
    (1 / 2 : Real)^K * (q : Real)^(-d) <= q.primeFactors.prod f := by
  let g (p : Nat) : Real := if p < K then 1 / 2 else 1
  have small : (1 / 2 : Real)^K <= q.primeFactors.prod g := by
    have card : (q.primeFactors.filter (fun p => p < K)).card <= K := by
      exact le_trans (card_le_card (t := range K)
        (fun p hp => mem_range.mpr (mem_filter.mp hp).2)) (card_range K).le
    unfold g
    rw [<- prod_filter, prod_const]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) card
  have large : (q : Real)^(-d) <= q.primeFactors.prod (fun p => (p : Real)^(-d)) := by
    have le := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), <- Nat.cast_prod]
    exact Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
      (Nat.cast_le.mpr le) (by linarith)
  refine le_trans (mul_le_mul small large (by positivity)
    (prod_nonneg fun p _ => by split <;> norm_num)) ?_
  rw [<- prod_mul_distrib]
  gcongr with p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  refine le_trans ?_ (hf p prime)
  have h2 : (2 : Real) <= p := by exact_mod_cast prime.two_le
  split
  . exact mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  . rename_i ge
    have h := Real.rpow_le_rpow (by positivity)
      (hK.trans (Nat.cast_le.mpr (le_of_not_gt ge))) hd.le
    rw [Real.rpow_inv_rpow (by norm_num) hd.ne'] at h
    rw [one_mul, Real.rpow_neg (by positivity), <- one_div]
    exact one_div_le_one_div_of_le (by norm_num) h

theorem siegelLowerAll :
    forall e : Real, 0 < e -> Exists fun c : Real => And (0 < c)
      (forall (q : Nat) [NeZero q] (chi : DirichletCharacter Complex q),
        chi ^ 2 = 1 -> Ne chi 1 -> c * (q : Real)^(-e) <= (chi.LFunction 1).re) := by
  intro e he
  let d := e / 2
  have hd : 0 < d := half_pos he
  cases siegelLower d hd with
  | intro c hc =>
    have cp := hc.1
    cases exists_nat_gt ((2 : Real)^(Inv.inv d)) with
    | intro K hK =>
      refine Exists.intro (c * (1 / 2)^K) (And.intro (by positivity) ?_)
      intro q _ chi hr hn
      have h3 := BombieriVinogradov.DirichletCharacter.three_le_conductor_of_ne_one chi hn
      have hdq := BombieriVinogradov.DirichletCharacter.conductor_le_level chi
      let _ : NeZero chi.conductor := NeZero.mk chi.conductor_ne_zero
      have hr' : chi.primitiveCharacter ^ 2 = 1 := by
        apply changeLevel_injective chi.conductor_dvd_level
        rw [map_pow, map_one, changeLevel_primitiveCharacter, hr]
      have hp := hc.2 _ _ h3 chi.primitiveCharacter_isPrimitive hr'
        (BombieriVinogradov.DirichletCharacter.primitiveCharacter_ne_one_of_ne_one chi hn)
      have lo : c * (q : Real)^(-d) <= (chi.primitiveCharacter.LFunction 1).re :=
        le_trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hdq)
            (by linarith)) cp.le) hp
      cases correction chi hr' with
      | intro f hf =>
        rw [LFunction_eq_primitive_mul_levelCorrection chi hn, hf.1,
          mul_comm (chi.primitiveCharacter.LFunction 1), Complex.re_ofReal_mul]
        have prod := productBound hd hK.le q f hf.2
        convert mul_le_mul prod lo (by positivity) (le_trans (by positivity) prod) using 1
        rw [show -e = -d + -d by unfold d; ring,
          Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q) : (0 : Real) < q)]
        ring

end Young.Analytic
