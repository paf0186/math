import PrimeOrders.Primes.NEEstimate
import PrimeOrders.Primes.Matrix
import PrimeOrders.Primes.Moment
import PrimeOrders.Primes.Parseval
import PrimeOrders.Primes.Empty

/- The nonempty interval input on the original grid suffices.
   Use the transfer on exceptional widths from Farrell 2612.09452v1,
   Section 4.2, after proving a bound on each cofactor interval. -/
open Filter Real Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem exceptional_count {N : Nat} {s : Stage} {h : Real}
    (good : forall n, N <= n -> n <= 2*N -> Odd n -> pass s n -> Width N n) :
    ((exceptional N).card : Real) <= ((thin N s h).card : Real) + (thickErrors N s h).card := by
  rw [<- Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  have mem := mem_filter.mp hn
  have loc := mem_Icc.mp mem.1
  have no : Not (pass s n) := fun yes => mem.2.2 (good n loc.1 loc.2 mem.2.1 yes)
  apply mem_union.mpr
  rcases lt_or_ge (blockTheta s n) ((s.h : Real)/(8*h)) with lo | hi
  . exact Or.inl (mem_filter.mpr (And.intro mem.1 lo))
  . exact Or.inr (mem_filter.mpr (And.intro mem.1 (And.intro no hi)))

theorem rare_ne (ne : NE) : Rare := by
  refine ne.elim fun alpha alt => ?_
  refine (choose_powers alt.2.1).elim fun beta b => b.2.2.elim fun k hk => ?_
  have hb := b.1
  have cap := b.2.1
  have bp : 0 < beta := by linarith
  have kp := hk.1
  have dp := sub_pos.mpr hk.2
  refine restricted_energy.elim fun A restrict => ?_
  refine (higher_moment k kp).elim fun B peak => ?_
  refine empty_blocks.elim fun C empty => ?_
  have ap := restrict.1
  have Bp := peak.1
  have cp := empty.1
  intro e ep
  have half : 0 < e/2 := by positivity
  have input := alt.2.2 (e/2/C) (by positivity)
  filter_upwards [ne_scale beta bp k, Removal.rho_lower, log_large 1024, eventually_gt_atTop 0,
    log_large (192*A*B/(e/2)), eventually_forall_ge_atTop.mpr input,
    eventually_forall_ge_atTop.mpr both_grids, eventually_forall_ge_atTop.mpr sized_stage,
    eventually_forall_ge_atTop.mpr (matrix_width beta hb cap),
    eventually_forall_ge_atTop.mpr (room_power dp)]
    with N choose rl big np large altX gridX sizeX matX slackX
  refine choose.elim fun r data => ?_
  let X := N*r
  let s := stage X r beta
  have g : Grid .original X r := data.1
  have rp := grid_pos g
  have nx : N <= X := Nat.le_mul_of_pos_right N rp
  have div : Dvd.dvd r X := dvd_mul_left r N
  have eq : X / r = N := Nat.mul_div_cancel N rp
  have eq' : (X : Real)/r = N := by rw [<- Nat.cast_div div (by positivity), eq]
  have eg := gridX X nx _ r g
  have sz : Sized N s := sizeX X nx r beta eg hb cap N (by rw [eq']; linarith)
  have lx := log_le_log (by positivity : (0 : Real) < N) (Nat.cast_le.mpr nx)
  have bigX := big.trans lx
  have stageSize := stage_bounds bigX eg hb
  have long : log N <= s.h := by
    apply lx.trans
    apply le_trans _ stageSize.1
    simpa only [pow_one] using (show log X^1 <= log X^35 by gcongr <;> linarith)
  have l : 2 <= log N := by linarith
  have sh : 0 < (s.h : Real) := by linarith
  have sy : (s.h : Real) <= s.Y := by linarith [sz.lower]
  have low := rl s (long.trans sy) sz.scale
  have qp : 0 < s.q := sz.dy.elim fun j hj => by rw [hj]; positivity
  have q2 : 2 <= s.q := by
    have le := Nat.le_of_dvd qp (show Dvd.dvd 8 s.q from modulus_eight X)
    omega
  have raw := altX X nx r g
  change Exists fun h : Real => 1 <= h /\ h <= (r : Real)^alpha /\
    emptyMass ((X : Real)/r) s.q h <= e/2/C*((X : Real)/r)*s.q.totient at raw
  rw [eq'] at raw
  refine raw.elim fun h hdata => ?_
  have hp : 0 < h := by linarith [hdata.1]
  have room := moment_room g kp (slackX X nx r g) hp hdata.2.1 sy
  have size : s.Y <= 2*s.h * log X^4 := stageSize.2.2
  have small : h <= s.h / (4 : Real) := by
    have sh1 : (1 : Real) <= s.h := by linarith
    apply short_enough (by linarith : 8 <= log X) hp _ room size
    exact Real.one_le_rpow sh1 (by positivity)
  have thinBound : ((thin N s h).card : Real) <= e/2*N := by
    have phi : (0 : Real) < s.q.totient := by exact_mod_cast Nat.totient_pos.mpr qp
    apply (empty.2 N s sz l long q2 h hdata.1 small).trans
    apply (mul_le_mul_of_nonneg_left hdata.2.2 (by positivity : 0 <= C/(s.q.totient : Real))).trans
    exact le_of_eq (by field_simp)
  have thickBound : ((thickErrors N s h).card : Real) <= e/2*N := by
    have lp : 0 < log N := by linarith
    have up : 0 < rho s := lt_of_lt_of_le (by positivity) low
    have pos := sz.hp
    let m := 8*s.h
    let _ : NeZero m := NeZero.of_pos (by unfold m; positivity)
    have cost : 192*A*B <= e/2*log X := by
      have le := large.trans lx
      field_simp at le
      linarith
    apply (restrict.2 N s sz l long up h hdata.1 m rfl).trans
    apply le_trans _ (ne_budget sz l long lx hp ap Bp cost room size low)
    exact mul_le_mul_of_nonneg_left (peak.2 N s sz l long data.2.2 m rfl) (by positivity)
  have good : forall n, N <= n -> n <= 2*N -> Odd n -> pass s n -> Width N n := by
    intro n lo hi odd yes
    refine (matX X nx r eg div n (by rw [eq]; omega) (by rwa [eq]) odd yes).elim
      fun d hd => ?_
    have bound : d <= r := (Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)).trans hd.2.2
    exact Exists.intro d (And.intro hd.1 (And.intro hd.2.1
      ((Nat.cast_le.mpr bound).trans data.2.1)))
  apply (exceptional_count (h := h) good).trans
  linarith only [thinBound, thickBound]

theorem orders_ne (ne : NE) : Conclusions := conclusions (count (rare_ne ne))

end Young.PrimeOrders.Primes
