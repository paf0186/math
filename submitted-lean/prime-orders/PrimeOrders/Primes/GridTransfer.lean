import PrimeOrders.Primes.Parameters

/- The interval integral is taken at the actual cofactor scale X/r.
   Divisibility is needed only in the count on dyadic target blocks. -/
open Filter Real Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem full_to_grid (si : FullSI) (d : Mode) : GridEstimate d 6 := by
  refine si.elim fun C h => Exists.intro C (And.intro h.1 ?_)
  refine (eventually_atTop.mp h.2).elim fun A all => ?_
  filter_upwards [both_grids, modulus_small, log_large 1024, eventually_gt_atTop 0,
    cofactor_large A] with X grid small big xp large r g
  let N := (X : Real)/r
  let s := standard X r
  have rp := grid_pos g
  have h0 : 0 < N := by unfold N; positivity
  have comp := cofactor_log xp g (N := N) (by change N <= 2*N; linarith)
  have qn : (s.q : Real) <= N := small.trans (comp.2.trans (by linarith [log_le_sub_one_of_pos h0]))
  have b := stage_bounds big (grid d r g) (le_refl (1/100))
  have hp : (1 : Real) <= s.h := le_trans
    (by simpa using (show log X^0 <= log X^35 by gcongr <;> linarith)) b.1
  have y : s.Y <= N := by
    have r0 : (0 : Real) < r := by positivity
    apply (Real.log_le_log_iff (by unfold s standard stage; dsimp; positivity) h0).mp
    change log ((r : Real)^(1/100 : Real)) <= _
    rw [Real.log_rpow r0]
    linarith [comp.2, (grid_logs xp g).2]
  have len : (s.h : Real) <= N := by
    have y0 : 10*(s.h : Real) <= s.Y := b.2.1
    linarith
  have r1 : (1 : Real) <= r := by exact_mod_cast rp
  have nx : N <= X := div_le_self (by positivity) r1
  have lp : 0 <= log N := by linarith [comp.2]
  intro _ _ a _ co
  apply (all N (large d r g) s.q a (modulus_dyadic X) qn co s.h hp len).trans
  change _ <= C*N*s.h*log X^6
  have cp := h.1
  gcongr

def BadCofactors (d : Mode) : Prop :=
  Filter.Eventually (fun X : Nat => Dyadic X -> forall r : Nat, Grid d X r ->
    let N := X/r
    ((failed (N/2) (2*N) (standard X r)).card : Real) <= 16000*N/log X^4) atTop

set_option maxRecDepth 8192 in
theorem length_margin {d : Mode} (C : Nat) (kind : d = .original \/ C = 6) :
    Filter.Eventually (fun X : Nat => forall r : Nat, Grid d X r ->
      log X^(C+1+14) <= (standard X r).h) atTop := by
  filter_upwards [long_cutoff ((C+1+14+5)*100), log_large 1024, both_grids]
    with X lower big grid r g
  rcases kind with k | k
  . subst d
    exact stage_length (by linarith) le_rfl (lower.trans g.2.1)
  . clear lower
    subst C
    exact le_trans (show log X^21 <= log X^35 by gcongr <;> linarith only [big])
      (stage_bounds big (grid d r g) (le_refl (1/100))).1

theorem bad_cofactors {d : Mode} {C : Nat} (kind : d = .original \/ C = 6)
    (si : GridEstimate d C) (disc : IntegralGrid) (cof : CofactorBound) :
    BadCofactors d := by
  refine si.elim fun K bound => ?_
  have kp := bound.1
  refine (eventually_atTop.mp (cof (C+1))).elim fun A all => ?_
  filter_upwards [bound.2, sized_stage, length_margin C kind, both_grids,
    quotient_large (max A 12), log_large 1024, log_large (2*(K*2^C)), eventually_gt_atTop 0]
    with X siX size len both large big cost xp dx r g
  have dv := grid_dvd dx g
  have rp := grid_pos g
  have eg := both d r g
  let N := X/r
  let s := standard X r
  have nh : ((N : Nat) : Real) = (X : Real)/r := Nat.cast_div dv (by positivity)
  have even : Even N := even_quotient dx g
  have half : (X : Real)/r <= 2*((N/2 : Nat) : Real) := by
    rw [<- nh, Nat.cast_div (even_iff_two_dvd.mp even) (by norm_num)]
    push_cast
    linarith
  have near : (X : Real)/r <= 2*(N : Real) := by rw [<- nh]; linarith
  have cp := (cofactor_log xp g near).2
  have low : max A 12 <= N := large d r g dv
  have np : 12 <= N := le_trans (le_max_right _ _) low
  have ln : 0 < log N := by linarith
  have lp : 0 < log X := by linarith
  have le : log N <= log X := log_le_log
    (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast Nat.div_le_self X r)
  have sz : Sized N s := size r _ eg le_rfl (by norm_num : (1/100 : Real) < 1/14) N near
  have halfsz : Sized (N/2) s := size r _ eg le_rfl (by norm_num : (1/100 : Real) < 1/14) _ half
  have h31 : log N^31 <= s.h := by
    apply le_trans _ (stage_bounds big eg (le_refl (1/100))).1
    exact le_trans (show log N^31 <= log X^31 by gcongr) (by gcongr <;> linarith)
  have hlong : log N^(C+1+14) <= s.h := by apply le_trans _ (len r g); gcongr
  have compensate : K*log X^C <= log N^(C+1) := by
    calc
      _ <= K*(2*log N)^C := by gcongr; linarith
      _ = K*2^C * log N^C := by rw [mul_pow, mul_assoc]
      _ <= log N * log N^C := by gcongr; linarith
      _ = _ := (pow_succ' _ _).symm
  have grid : GridSI N s.q s.h (log N^(C+1)) := by
    apply disc _ _ _ _ np sz.hp
    intro a aq co
    have main : meanSq ((X : Real)/r) s.q a s.h <= K*((X : Real)/r)*s.h*log X^C :=
      siX r g a aq co
    rw [<- nh] at main
    apply main.trans
    rw [show K*N*s.h*log X^C = K*log X^C*N*s.h by ring]
    gcongr
  apply (all N (le_trans (le_max_left _ _) low) s even sz halfsz h31 hlong grid).trans
  change 1000*(N : Real)/log N^4 <= 16000*N/log X^4
  calc
    _ = 16000*N/(2*log N)^4 := by ring
    _ <= _ := by gcongr; linarith

end Young.PrimeOrders.Primes
