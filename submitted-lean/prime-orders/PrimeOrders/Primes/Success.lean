import PrimeOrders.Primes.Tests

/- From a divisor accepted by either test to all the asserted orders.
   The finite packet and filling steps use Young 2612.10047v1,
   Sections 2 and 8, and Farrell 2612.09452v1, Lemma 4.3. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem packets (X : Nat) : Eight.Packets (8*X) (packetIndex X) :=
  (Classical.choose_spec (Eight.commonPackets (8*X))).2.2

theorem modulus_growth (c a : Real) (hc : 0 < c) (ha : 0 < a) :
    Filter.Eventually (fun X : Nat => c*modulus X <= Real.log (Real.log X)^a) atTop := by
  filter_upwards [Eight.packetGrowth c a hc ha] with X h
  exact h _ (Classical.choose_spec (Eight.commonPackets (8*X))).2.1

theorem modulus_dyadic (X : Nat) : Dyadic (modulus X) :=
  Exists.intro _ (Eight.modulus_pow _)

theorem modulus_eight (X : Nat) : Dvd.dvd 8 (modulus X) := by
  rw [modulus, Eight.modulus_pow]
  exact Nat.pow_dvd_pow 2 (by omega : 3 <= 7 + 72 * Eight.B (packetIndex X))

theorem log_large (c : Real) :
    Filter.Eventually (fun X : Nat => c <= Real.log X) atTop :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))).eventually
    (eventually_ge_atTop c)

theorem long_cutoff (a : Nat) : Filter.Eventually (fun X : Nat =>
    Real.log X ^ a <= cutoff .original X) atTop := by
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [log_large 1, inf.eventually
    (PrimesReview.log_pow_le_rpow 1 a (by norm_num : (0 : Real) < 9/10))] with X big pow
  have pos : 0 < Real.log X := by linarith
  change (a : Real) * Real.log (Real.log X)^1 <= Real.log X ^ (9/10 : Real) at pow
  rw [pow_one] at pow
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow]
  exact pow

theorem both_grids : Filter.Eventually (fun X : Nat =>
    forall (d : Mode) (r : Nat), Grid d X r -> Grid .extended X r) atTop := by
  filter_upwards [long_cutoff 4000] with X h d r hr
  cases d with
  | original => exact And.intro hr.1 (And.intro (h.trans hr.2.1) hr.2.2)
  | extended => exact hr

theorem grid_pos {d : Mode} {X r : Nat} (hr : Grid d X r) : 0 < r := by
  refine hr.1.elim fun k hk => ?_
  rw [hk]
  positivity

theorem grid_le {d : Mode} {X r : Nat} (xp : 1 <= X) (hr : Grid d X r) : 2*r <= X := by
  have x1 : (1 : Real) <= X := by exact_mod_cast xp
  have le := Real.rpow_le_rpow_of_exponent_le x1 (by norm_num : (1/10 : Real) <= 1)
  rw [Real.rpow_one] at le
  exact_mod_cast hr.2.2.trans le

theorem grid_dvd {d : Mode} {X r : Nat} (dx : Dyadic X) (hr : Grid d X r) :
    Dvd.dvd r X := by
  refine dx.elim fun i hi => ?_
  subst X
  refine hr.1.elim fun j hj => ?_
  subst r
  have le := grid_le (show 1 <= 2^i from Nat.one_le_iff_ne_zero.mpr (by positivity)) hr
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega))

def Fits (X : Nat) : Prop :=
  forall (d : Mode) (r : Nat), Grid d X r -> Dvd.dvd r X ->
    forall n : Nat, X/r/2 <= n -> n <= 2*(X/r) -> Odd n -> pass (standard X r) n ->
      Exists fun a : Nat => Odd a /\ R (2*n) (4*a) /\ a*2^(packetIndex X) <= r

theorem fits (mat : MatrixWidth) : Filter.Eventually Fits atTop := by
  filter_upwards [both_grids, mat (1/100) le_rfl (by norm_num)] with X grid ready
  exact fun d r h => ready r (grid d r h)

theorem order_of_hit {X m : Nat} {d : Mode} {T : Finset Nat} (ok : Fits X)
    (dx : Dyadic X) (lo : X <= m) (hi : m < 2*X) (odd : Odd m)
    (fill : forall p : Nat, Membership.mem T p -> H (4*p)) (hit : hits d X m T) :
    H (8*m) := by
  refine hit.elim fun p hp => hp.2.2.elim fun r h => ?_
  have pt := hp.1
  have divides := hp.2.1
  have span := h.1
  have yes := h.2
  have rp := grid_pos span.1
  have pp : 0 < p := rp.trans span.2.1
  have dv := grid_dvd dx span.1
  let n := m/p
  have fact : p*n = m := Nat.mul_div_cancel' divides
  have blocks := Nat.mul_div_cancel' dv
  have low : X/r <= 2*n := by
    apply Nat.le_of_mul_le_mul_left _ rp
    calc
      _ = X := blocks
      _ <= p*n := by rwa [fact]
      _ <= 2*r*n := Nat.mul_le_mul_right _ span.2.2
      _ = r*(2*n) := by ring
  have high : n <= 2*(X/r) := by
    apply Nat.le_of_mul_le_mul_left _ rp
    calc
      r*n <= p*n := Nat.mul_le_mul_right _ span.2.1.le
      _ <= 2*X := by rw [fact]; omega
      _ = r*(2*(X/r)) := by rw [mul_left_comm, blocks]
  have on : Odd n := (Nat.odd_mul.mp (show Odd (p*n) by rwa [fact])).2
  refine (ok d r span.1 dv n (by omega) high on yes).elim fun a ha => ?_
  have nm := (Nat.le_mul_of_pos_left n pp).trans fact.le
  have dy := (packets X).width on.pos (by omega : n <= 8*X)
  rw [<- fact]
  exact Eight.order8 dy ha.2.1 ha.1 (ha.2.2.trans span.2.1.le) (fill p pt)

theorem pred_of_test {b P : Nat} {d : Mode} {T : Nat -> Finset Nat}
    (good : forall X : Nat, b <= X -> Fits X)
    (fill : forall X p : Nat, b <= X -> Membership.mem (T X) p -> H (4*p))
    (yes : succeeds b d T P) : Predecessor P := by
  refine yes.elim fun j hj => hj.elim fun m hm => hm.elim fun X h => ?_
  have j1 := h.1
  have om := h.2.1
  have eq := h.2.2.1
  have dx := h.2.2.2.1
  have bx := h.2.2.2.2.1
  have mem := h.2.2.2.2.2
  have order := order_of_hit (good X bx) dx mem.1 mem.2.1 om (fun p => fill X p bx) mem.2.2
  refine Exists.intro (j-1) (Exists.intro m (And.intro om (And.intro ?_ order)))
  rw [Nat.sub_add_cancel j1, eq]
  omega

theorem first_fill (X p : Nat) (mem : Membership.mem (firstFills X) p) :
    H (4*p) := by
  have h := mem_filter.mp mem
  have prime := (mem_filter.mp h.1).2
  refine h.2.elim fun r hrp => ?_
  have hr := hrp.1
  have upper := hrp.2.2
  have xp : 1 <= X := by
    by_contra! small
    have rp := grid_pos hr
    have lim := hr.2.2
    rw [show X = 0 by omega, Nat.cast_zero, Real.zero_rpow (by norm_num : Ne (1/10 : Real) 0)] at lim
    have r0 : (0 : Real) < r := by exact_mod_cast rp
    linarith
  have rx := grid_le xp hr
  exact (packets X).predecessor prime.1 (by omega) (dvd_trans (Eight.B_dvd_M _) prime.2)

theorem eligible_fill {b : Nat} (good : forall X : Nat, b <= X -> Fits X)
    (d : Mode) (X p : Nat) (mem : Membership.mem (eligibleFills b d X) p) :
    H (4*p) := by
  have h := mem_filter.mp mem
  have prime := (mem_filter.mp (mem_filter.mp h.1).1).2
  have use := pred_of_test good (fun x r _ => first_fill x r) h.2
  exact primeOrder (b := 3) prime.1 use (by decide) prime.2

theorem failures_subset (mat : MatrixWidth) (d : Mode) :
    Filter.Eventually (fun b : Nat => forall P : Nat, P.Prime -> Odd P ->
      fails P -> missed b d P) atTop := by
  refine (eventually_atTop.mp (fits mat)).elim fun b ready => ?_
  filter_upwards [eventually_ge_atTop b] with t bt P prime odd bad yes
  have good := fun X (tx : t <= X) => ready X (bt.trans tx)
  have use := pred_of_test good (fun x r _ => eligible_fill good d x r) yes
  rcases bad with e | e | h | h
  . exact e (by_valuation prime use)
  . have two : Dvd.dvd 2 (P-1) := by rw [Nat.odd_iff] at odd; omega
    exact e (primeOrder (b := 1) prime use (by decide) two)
  . exact h.2 (primeOrder (b := 2) prime use (by decide) h.1)
  . exact h.2 (primeOrder (b := 3) prime use (by decide) h.1)

end Young.PrimeOrders.Primes
