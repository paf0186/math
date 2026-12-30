import Package.Gap
import Package.Transfers.Cells
import PrimeOrders.Primes.SumBlocks
import Young.WeightedMean

/-! The unconditional integer deduction from Young 2612.10047, Sections 2.1,
8 and 11. The successful-divisor estimate is the analytic hypothesis. -/
open Filter Finset
open scoped Classical Topology
noncomputable section
namespace Young.SignedOrders
open Eight Eight.Rows.Signed PrimeOrders PrimeOrders.Primes
open ButsonTowers.ShortIntervalBound

/-- The common order is B = 2^(k+1) as in Young, Section 2.1. -/
def YoungPacketSchedule (k : Nat -> Nat) : Prop :=
  (forall X, 2 <= k X /\ Packets (4*X) (k X)) /\
  Exists fun C : Nat => Filter.Eventually (fun X : Nat =>
    k X+1 <= C*11^logStar (X : Real)) atTop

/-- The test in Young, Section 8, with [z-4H,z-3H) written without
    truncated subtraction. The scale conditions are those of the original grid. -/
def YoungHit (k X m : Nat) : Prop :=
  Exists fun R : Nat => Exists fun r : Nat => Exists fun p : Nat => Exists fun e : Nat =>
    let s := cofactorStage X R k
    let n := m/r
    let z := s.h*(n/s.h)
    InScale .original X r R /\ r.Prime /\ Dvd.dvd (Eight.M k) (r-1) /\ Dvd.dvd r m /\
    p.Prime /\ z <= p+4*s.h /\ p+3*s.h < z /\
    e.Prime /\ s.Y < (e : Real) /\ (e : Real) <= 2*s.Y /\
    Dvd.dvd (Eight.M k*e) (2*n-1-p)

/-- Young's sum over the union of primes in the Section 8 scales. -/
def YoungMass (k X : Nat) : Real := Young.recip (onGridFills .original X (Eight.M k))

/-- Section 11 gives mass (log log X)^(1-o(1)) and O(X/mu) odd integers
    in [X,2X] with no successful Section 8 divisor. -/
def YoungDivisorEstimate : Prop :=
  forall k : Nat -> Nat, YoungPacketSchedule k ->
    (Exists fun err : Nat -> Real => Tendsto err atTop (nhds 0) /\
      Filter.Eventually (fun X : Nat =>
        YoungMass (k X) X = Real.log (Real.log X)^(1-err X)) atTop) /\
    Exists fun C : Real => 0 < C /\ Filter.Eventually (fun X : Nat =>
      (((Icc X (2*X)).filter fun m => Odd m /\ Not (YoungHit (k X) X m)).card : Real)
        <= C*X/YoungMass (k X) X) atTop

/-- The excluded predecessor is an even power of two times an odd integer
    congruent to one modulo eight. -/
def YoungExcluded (m : Nat) : Prop :=
  Exists fun h : Nat => Exists fun t : Nat => 1 <= h /\ m-1 = 4^h*(8*t+1)

def YoungAdmissible (m : Nat) : Prop := 1 < m /\ Not (YoungExcluded m)

private theorem four_mul_le_two_pow {n : Nat} (hn : 4 <= n) : 4*n <= 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

private theorem logStar_mono {x y : Real} (le : x <= y) : logStar x <= logStar y :=
  logStar_le_of_le_tower (le.trans (le_tower_logStar y))

private def youngIndex (A X : Nat) : Nat := max (A+2) (Classical.choose (commonPackets (4*X)))

private theorem young_schedule (A : Nat) : YoungPacketSchedule (youngIndex A) := by
  constructor
  . intro X
    have spec := Classical.choose_spec (commonPackets (4*X))
    refine And.intro (by unfold youngIndex; omega) ?_
    intro n hn nx
    apply packetAt_widen _ (spec.2.2 n hn nx)
    unfold youngIndex
    omega
  refine Exists.intro (4644945*11+(A+3)) ?_
  filter_upwards [eventually_ge_atTop 4] with X big
  let j := logStar (X : Real)
  have xt : X <= tower j := by exact_mod_cast le_tower_logStar (X : Real)
  have near : logStar (4*X : Nat) <= j+1 := by
    apply logStar_le_of_le_tower
    push_cast
    exact_mod_cast ((Nat.mul_le_mul_left 4 xt).trans
      (four_mul_le_two_pow (big.trans xt)) : 4*X <= tower (j+1))
  have hk := (Classical.choose_spec (commonPackets (4*X))).2.1
  have bound : Classical.choose (commonPackets (4*X))+1 <= (4644945*11)*11^j := by
    calc
      _ <= 4644945*11^logStar (4*X : Nat) := hk
      _ <= 4644945*11^(j+1) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hu : 1 <= 11^j := Nat.succ_le_of_lt (by positivity)
  unfold youngIndex
  change max (A+2) (Classical.choose (commonPackets (4*X)))+1 <= (4644945*11+(A+3))*11^j
  rw [Nat.add_mul]
  have hA : A+3 <= (A+3)*11^j := by simpa using Nat.mul_le_mul_left (A+3) hu
  omega

private theorem young_growth (A : Nat) : Filter.Eventually (fun X : Nat =>
    256*(Eight.M (youngIndex A X) : Real) <= Real.log (Real.log X)) atTop := by
  have cap : Filter.Eventually (fun X : Nat => A+3 <=
      4644945*11^logStar ((8*X : Nat) : Real)) atTop := by
    have t : Tendsto (fun X : Nat => ((8*X : Nat) : Real)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun X => show X <= 8*X by omega) tendsto_id)
    filter_upwards [(logStar_tendsto.comp t).eventually_ge_atTop (A+3)] with X h
    change A+3 <= logStar ((8*X : Nat) : Real) at h
    have i := (Nat.lt_two_pow_self (n := logStar ((8*X : Nat) : Real))).le
    exact ((h.trans i).trans (Nat.pow_le_pow_left (by decide : 2 <= 11) _)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  filter_upwards [packetGrowth 256 1 (by norm_num) (by norm_num), cap] with X h cap
  rw [<- Real.rpow_one (Real.log (Real.log X))]
  apply h
  have spec := (Classical.choose_spec (commonPackets (4*X))).2.1
  have mono : logStar (4*X : Nat) <= logStar (8*X : Nat) :=
    logStar_mono (by exact_mod_cast (show 4*X <= 8*X by omega))
  have hk : Classical.choose (commonPackets (4*X))+1 <=
      4644945*11^logStar (8*X : Nat) := spec.trans (by gcongr)
  unfold youngIndex
  omega

private theorem young_mass_atTop {k : Nat -> Nat} (h : Exists fun err : Nat -> Real =>
    Tendsto err atTop (nhds 0) /\ Filter.Eventually (fun X : Nat =>
      YoungMass (k X) X = Real.log (Real.log X)^(1-err X)) atTop) :
    Tendsto (fun X : Nat => YoungMass (k X) X) atTop atTop := by
  refine h.elim fun err he => ?_
  have inf := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := Real)))
  apply tendsto_atTop.2
  intro b
  filter_upwards [he.2, he.1.eventually (eventually_lt_nhds (by norm_num : (0 : Real) < 1/2)),
    inf.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0 : Real) < 1/2)).comp inf).eventually_ge_atTop b]
    with X eq small large power
  rw [eq]
  exact power.trans (Real.rpow_le_rpow_of_exponent_le large (by linarith))

/-- If the predecessor valuation is below A, a forbidden gap in the opposite
    congruence class forces exactly YoungExcluded. -/
theorem threeSquares_of_young_gap {A m v : Nat} (hm : YoungAdmissible m)
    (cut : Not (Dvd.dvd (2^A) (m-1))) (even : v % 2 = 0)
    (opp : Dvd.dvd (2^(A+3)) ((m-1)+v)) : ThreeSquares v := by
  apply (_root_.ThreeSquares.sum_three_sq_iff _).2
  intro bad
  cases bad with
  | intro h bad =>
    cases bad with
    | intro t ht =>
      have hp : 1 <= h := by
        by_contra! hn
        rw [show h = 0 by omega, pow_zero, one_mul] at ht
        omega
      have fact : 4^h = 2^(2*h) := by rw [pow_mul]; rfl
      have hr : 2*h < A := by
        by_contra! ha
        have dv : Dvd.dvd (2^A) v := by
          rw [ht, fact]
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha) _
        exact cut ((Nat.dvd_add_iff_left dv).mpr
          (dvd_trans (Nat.pow_dvd_pow 2 (by omega : A <= A+3)) opp))
      have modulus : 2^(2*h+3) = 4^h*8 := by rw [pow_add, <- fact]; rfl
      have dv := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2*h+3 <= A+3)) opp
      rw [modulus] at dv
      cases dv with
      | intro q hq =>
        rw [ht, mul_assoc] at hq
        have small : 8*t+7 <= 8*q := Nat.le_of_mul_le_mul_left (by omega) (by positivity : 0 < 4^h)
        have split : 8*q = 8*t+7 + (8*(q-t-1)+1) := by omega
        rw [split, Nat.mul_add (4^h) (8*t+7)] at hq
        exact hm.2 (Exists.intro h (Exists.intro (q-t-1) (And.intro hp (by omega))))

private theorem young_pass {X R k m r p e : Nat}
    (pr : p.Prime) (lower : (cofactorStage X R k).h*((m/r)/(cofactorStage X R k).h) <=
      p+4*(cofactorStage X R k).h)
    (upper : p+3*(cofactorStage X R k).h < (cofactorStage X R k).h*((m/r)/(cofactorStage X R k).h))
    (pe : e.Prime) (elo : (cofactorStage X R k).Y < (e : Real))
    (ehi : (e : Real) <= 2*(cofactorStage X R k).Y)
    (hd : Dvd.dvd (Eight.M k*e) (2*(m/r)-1-p)) : pass (cofactorStage X R k) (m/r) := by
  let s := cofactorStage X R k
  let n := m/r
  have yp : 0 <= s.Y := by unfold s cofactorStage standard stage; dsimp; positivity
  have ppos := pr.two_le
  have pbound : p <= 2*n-1 := by
    have zbound := Nat.mul_div_le n s.h
    exact by dsimp [s, n] at zbound; omega
  have clsEq : Nat.ModEq s.q p (cls s.q n) := by
    have dz : Dvd.dvd s.q (2*n-1-p) := dvd_trans (dvd_mul_right (Eight.M k) e) hd
    have heq := (Nat.modEq_iff_dvd' pbound).mpr dz
    exact heq.trans (Nat.mod_modEq _ _).symm
  refine Exists.intro p (And.intro ?_ (Exists.intro e ?_))
  . refine mem_filter.mpr (And.intro (mem_Ioc.mpr ?_) (And.intro pr clsEq))
    unfold base
    exact And.intro (by omega) (by omega)
  . refine And.intro (mem_filter.mpr (And.intro (mem_Ioc.mpr ?_) pe))
      (dvd_trans (dvd_mul_left e (Eight.M k)) hd)
    exact And.intro ((Nat.floor_lt yp).mpr elo) (Nat.le_floor ehi)

private theorem young_quaternary_block (A : Nat) : Filter.Eventually (fun X : Nat =>
    Dyadic X -> forall m : Nat, X <= m -> m <= 2*X -> Odd m -> YoungAdmissible m ->
    Not (Dvd.dvd (2^A) (m-1)) -> YoungHit (youngIndex A X) X m -> Quaternary (4*m)) atTop := by
  let k := youngIndex A
  have spec := (young_schedule A).1
  filter_upwards [eventually_ge_atTop 1, eventually_quaternary_of_pass k
    (fun X => (spec X).1) (fun X => (spec X).2) (young_growth A)] with X xp build
  intro dx m lo hi odd good cut hit
  refine hit.elim fun R hR => hR.elim fun r hr => hr.elim fun p hp => hp.elim fun e he => ?_
  have span := he.1
  have pr := he.2.1
  have residue := he.2.2.1
  have divides := he.2.2.2.1
  have tests := he.2.2.2.2
  have passed := young_pass tests.1 tests.2.1 tests.2.2.1 tests.2.2.2.1
    tests.2.2.2.2.1 tests.2.2.2.2.2.1 tests.2.2.2.2.2.2
  have bounds := cofactor_bounds dx lo hi span divides
  let n := m/r
  have fact : r*n = m := Nat.mul_div_cancel' divides
  have on : Odd n := (Nat.odd_mul.mp (show Odd (r*n) by rwa [fact])).2
  have seed : H (4*r) := (spec X).2.predecessor pr
    (by have := (grid_le xp span.1); have := span.2.2; omega)
    (dvd_trans (B_dvd_M _) residue)
  have divPow : Dvd.dvd (2^(A+3)) (Eight.M (k X)) := by
    have hk : A+2 <= k X := le_max_left _ _
    have h : Dvd.dvd (2^(A+3)) (2^(k X+1)) := Nat.pow_dvd_pow 2 (by omega)
    rw [pow_succ' 2 (k X)] at h
    exact dvd_trans h (B_dvd_M _)
  have evenM : Dvd.dvd 2 (Eight.M (k X)) := dvd_trans (dvd_mul_right 2 _) (B_dvd_M _)
  have gap (u : Nat) (hu : Dvd.dvd (Eight.M (k X)) (n+u)) : ThreeSquares (u+1) := by
    have even := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans evenM hu)
    have add := dvd_add hu (dvd_mul_of_dvd_left residue n)
    have eq : (r-1)*n+n=m := calc
      _ = (r-1+1)*n := by rw [Nat.add_mul, one_mul]
      _ = m := by rw [Nat.sub_add_cancel pr.one_le, fact]
    have opp : Dvd.dvd (Eight.M (k X)) ((m-1)+(u+1)) := by
      convert add using 1
      omega
    rw [Nat.odd_iff] at on
    exact threeSquares_of_young_gap good cut (by omega) (dvd_trans divPow opp)
  have q := build span bounds.1 bounds.2 on passed gap seed
  convert q using 1
  calc
    4*m = 4*(r*n) := by rw [fact]
    _ = 4*n*r := by ring

private def oddRejects (F : Nat -> Prop) (s : Finset Nat) : Finset Nat :=
  s.filter fun m => Odd m /\ Not (F m)

/-- A density-zero exceptional set in the dyadic blocks has density zero in
    initial intervals. -/
private theorem zero_of_dyadic_blocks (F : Nat -> Prop)
    (h : forall eps : Real, 0 < eps -> Filter.Eventually (fun X : Nat => Dyadic X ->
      ((oddRejects F (Ico X (2*X))).card : Real) <= eps*X) atTop) : AlmostOdd F := by
  intro eps ep
  refine (eventually_atTop.mp (h (eps/4) (by positivity))).elim fun b ready => ?_
  have sum : forall j : Nat, ((oddRejects F (Ico 1 (2^j))).card : Real) <= 2*b+(eps/4)*2^j := by
    intro j
    induction j with
    | zero => simp [oddRejects]; positivity
    | succ j ih =>
      rw [pow_succ', pow_succ']
      by_cases le : b <= 2^j
      . have hblock := ready _ le (Exists.intro j rfl)
        have part : oddRejects F (Ico 1 (2*2^j)) =
            max (oddRejects F (Ico 1 (2^j))) (oddRejects F (Ico (2^j) (2*2^j))) := by
          have intervals : Ico 1 (2*2^j) = max (Ico 1 (2^j)) (Ico (2^j) (2*2^j)) := by
            have pos : 1 <= 2^j := Nat.one_le_two_pow
            ext m
            simp only [mem_union, mem_Ico]
            omega
          unfold oddRejects
          rw [intervals, filter_union]
        rw [part]
        have card : ((max (oddRejects F (Ico 1 (2^j))) (oddRejects F (Ico (2^j) (2*2^j)))).card : Real)
            <= ((oddRejects F (Ico 1 (2^j))).card : Real)+((oddRejects F (Ico (2^j) (2*2^j))).card : Real) := by
          exact_mod_cast card_union_le _ _
        simp only [Nat.cast_pow, Nat.cast_ofNat] at hblock
        nlinarith only [ih, hblock, card]
      . have size := card_filter_le (Ico 1 (2*2^j)) (fun m => Odd m /\ Not (F m))
        rw [Nat.card_Ico] at size
        have le' : ((oddRejects F (Ico 1 (2*2^j))).card : Real) <= 2*(b : Real) := by
          exact_mod_cast (show (oddRejects F (Ico 1 (2*2^j))).card <= 2*b by
            unfold oddRejects
            omega)
        have nonneg : 0 <= (eps/4)*(2*(2 : Real)^j) := by positivity
        linarith
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := Real)).eventually_ge_atTop (4*b/eps)] with x xp large
  change ((oddRejects F (Icc 1 x)).card : Real) <= eps*x
  refine (SumBlocks.dyadic_index xp).elim fun j hj => ?_
  have hj' : (2 : Real)^j <= x := by exact_mod_cast hj.2.1
  have hx : oddRejects F (Icc 1 x) <= oddRejects F (Ico 1 (2^(j+1))) := by
    intro m hm
    have hmem := mem_filter.mp hm
    exact mem_filter.mpr (And.intro (mem_Ico.mpr (And.intro (mem_Icc.mp hmem.1).1
      ((mem_Icc.mp hmem.1).2.trans_lt (by simpa only [pow_succ'] using hj.2.2)))) hmem.2)
  have compare : ((oddRejects F (Icc 1 x)).card : Real) <= ((oddRejects F (Ico 1 (2^(j+1)))).card : Real) :=
    Nat.cast_le.mpr (card_le_card hx)
  have small : 2*(b : Real) <= eps*x/2 := by
    field_simp [ep.ne'] at large
    linarith
  have term := mul_le_mul_of_nonneg_left hj' (show 0 <= eps/4 by positivity)
  have total := sum (j+1)
  simp only [pow_succ'] at total compare
  nlinarith only [total, compare, small, term]

private theorem tail_card (d x : Nat) :
    (((Icc 1 x).filter fun m => Dvd.dvd d (m-1)).card : Real) <= (x : Real)/d+1 := by
  apply Young.card_le_of_modEq _ (filter_subset _ _)
  intro m hm n hn
  have le1 := (mem_Icc.mp (mem_filter.mp hm).1).1
  have le2 := (mem_Icc.mp (mem_filter.mp hn).1).1
  exact ((Nat.modEq_iff_dvd' le1).mpr (mem_filter.mp hm).2).symm.trans
    ((Nat.modEq_iff_dvd' le2).mpr (mem_filter.mp hn).2)

set_option maxHeartbeats 1200000 in
/-- The signed fill applied to the divisor estimate of Young 2612.10047,
    Sections 9 and 11, gives the quaternary orders on the admissible set
    with o(x) exceptions. -/
theorem young_almost_odd (young : YoungDivisorEstimate) :
    AlmostOdd (fun m => YoungAdmissible m -> Quaternary (4*m)) := by
  apply zero_of_dyadic_blocks
  intro eps ep
  refine (exists_nat_gt (8/eps)).elim fun A hA => ?_
  have alt := young (youngIndex A) (young_schedule A)
  refine alt.2.elim fun C hc => ?_
  have hpow : 8/eps <= (2 : Real)^A := hA.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := A)).le)
  have mass := young_mass_atTop alt.1
  filter_upwards [hc.2, young_quaternary_block A, eventually_ge_atTop 1,
    mass.eventually_ge_atTop (max 1 (2*C/eps)),
    (tendsto_natCast_atTop_atTop (R := Real)).eventually_ge_atTop (4/eps)]
    with X hcount build xp mb large dx
  let F := oddRejects (fun m => YoungAdmissible m -> Quaternary (4*m)) (Ico X (2*X))
  change (F.card : Real) <= eps*X
  let Miss := (Icc X (2*X)).filter fun m => Odd m /\ Not (YoungHit (youngIndex A X) X m)
  let Tail := (Icc 1 (2*X)).filter fun m => Dvd.dvd (2^A) (m-1)
  have sub : F <= max Miss Tail := by
    intro m hm
    have fm : Membership.mem (Ico X (2*X)) m /\ Odd m /\
        Not (YoungAdmissible m -> Quaternary (4*m)) := by
      simpa only [F, oddRejects, mem_filter] using hm
    have bounds := mem_Ico.mp fm.1
    have good := (not_imp.mp fm.2.2).1
    by_cases div : Dvd.dvd (2^A) (m-1)
    . exact mem_union.mpr (Or.inr (mem_filter.mpr
        (And.intro (mem_Icc.mpr (And.intro (xp.trans bounds.1) bounds.2.le)) div)))
    . refine mem_union.mpr (Or.inl (mem_filter.mpr (And.intro
        (mem_Icc.mpr (And.intro bounds.1 bounds.2.le)) (And.intro fm.2.1 ?_))))
      exact fun hit => fm.2.2 (fun _ => build dx m bounds.1 bounds.2.le fm.2.1 good div hit)
  have tail : (Tail.card : Real) <= ((2*X : Nat) : Real)/(2^A : Real)+1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tail_card (2^A) (2*X)
  have card : (F.card : Real) <= (Miss.card : Real)+(Tail.card : Real) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have mp : 0 < YoungMass (youngIndex A X) X := zero_lt_one.trans_le ((le_max_left _ _).trans mb)
  have mlarge : 2*C/eps <= YoungMass (youngIndex A X) X := (le_max_right _ _).trans mb
  have miss : (Miss.card : Real) <= (eps/2)*X := hcount.trans (by
    field_simp [mp.ne']
    field_simp [ep.ne'] at mlarge
    nlinarith only [mlarge])
  have tail1 : (2*(X : Real))/(2^A : Real) <= (eps/4)*X := by
    have powPos : 0 < (2 : Real)^A := by positivity
    field_simp [powPos.ne']
    field_simp [ep.ne'] at hpow
    nlinarith only [hpow]
  have tail2 : (1 : Real) <= eps/4*X := by
    field_simp [ep.ne'] at large
    linarith
  push_cast at tail
  linarith

/-- Count a progression starting at a positive representative. -/
private def progression (x a d : Nat) : Finset Nat :=
  (Icc 1 x).filter fun m => Exists fun t : Nat => m = a+d*t

private theorem progression_card {x a d : Nat} (ha : 0 < a) (hd : 0 < d) (hx : a <= x) :
    (progression x a d).card = (x-a)/d+1 := by
  have eq : progression x a d = (range ((x-a)/d+1)).image (fun t => a+d*t) := by
    ext m
    constructor
    . intro hm
      have h := mem_filter.mp hm
      refine h.2.elim fun t ht => ?_
      have le : t <= (x-a)/d := (Nat.le_div_iff_mul_le hd).mpr (by
        have mx := (mem_Icc.mp h.1).2
        rw [mul_comm]
        omega)
      exact mem_image.mpr (Exists.intro t (And.intro (mem_range.mpr (by omega)) ht.symm))
    . intro hm
      refine (mem_image.mp hm).elim fun t ht => ?_
      have le : t <= (x-a)/d := by have := mem_range.mp ht.1; omega
      have bound := (Nat.le_div_iff_mul_le hd).mp le
      rw [mul_comm] at bound
      have mem : Membership.mem (Icc 1 x) m := mem_Icc.mpr (by omega)
      exact mem_filter.mpr (And.intro mem (Exists.intro t ht.2.symm))
  rw [eq, card_image_of_injective, card_range]
  intro t s eq
  exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel eq)

private theorem progression_density {a d : Nat} (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun x : Nat => ((progression x a d).card : Real)/x) atTop (nhds (1/(d : Real))) := by
  have dp : (0 : Real) < d := by exact_mod_cast hd
  have d1 : (1 : Real) <= d := by exact_mod_cast hd
  apply Metric.tendsto_nhds.2
  intro eps ep
  filter_upwards [eventually_ge_atTop a,
    (tendsto_natCast_atTop_atTop (R := Real)).eventually_gt_atTop (((a : Real)+1)/eps)]
    with x ax large
  have xp : (0 : Real) < x := by exact_mod_cast (ha.trans_le ax)
  have decomp := Nat.div_add_mod (x-a) d
  rw [Nat.mul_comm d] at decomp
  have rem := Nat.mod_lt (x-a) hd
  have decomp' : (((x-a)/d : Nat) : Real)*d+((x-a)%d : Nat)+a = (x : Real) := by
    exact_mod_cast (show (x-a)/d*d+(x-a)%d+a=x by omega)
  have rem' : (((x-a)%d : Nat) : Real) < d := by exact_mod_cast rem
  have rem0 : 0 <= (((x-a)%d : Nat) : Real) := by positivity
  have aMul := mul_le_mul_of_nonneg_left d1 ((Nat.cast_nonneg a : (0 : Real) <= a))
  rw [Real.dist_eq, progression_card ha hd ax, Nat.cast_add, Nat.cast_one, abs_lt]
  field_simp [ep.ne'] at large
  constructor <;> field_simp [dp.ne', xp.ne'] <;>
    nlinarith only [decomp', rem', rem0, dp, aMul, mul_lt_mul_of_pos_right large dp]

private def excludedClass (x i : Nat) : Finset Nat :=
  (Icc 1 x).filter fun m => Exists fun t : Nat => m-1 = 4^(i+1)*(8*t+1)

private theorem excludedClass_eq (x i : Nat) :
    excludedClass x i = progression x (4^(i+1)+1) (8*4^(i+1)) := by
  ext m
  simp only [excludedClass, progression, mem_filter]
  apply and_congr_right
  intro hm
  have hm1 := (mem_Icc.mp hm).1
  have eq (t : Nat) : 4^(i+1)*(8*t+1)+1 = (4^(i+1)+1)+(8*4^(i+1))*t := by ring
  constructor
  . intro h
    refine h.elim fun t ht => Exists.intro t ?_
    rw [<- eq, <- ht, Nat.sub_add_cancel hm1]
  . intro h
    refine h.elim fun t ht => Exists.intro t ?_
    rw [ht, <- eq, Nat.add_sub_cancel]

private theorem excludedClass_disjoint (x : Nat) {i j : Nat} (ne : Ne i j) :
    Disjoint (excludedClass x i) (excludedClass x j) := by
  rw [Finset.disjoint_left]
  intro m hi hj
  have small {i j : Nat} (lt : i < j) (hi : Membership.mem (excludedClass x i) m)
      (hj : Membership.mem (excludedClass x j) m) : False := by
    refine (mem_filter.mp hi).2.elim fun s hs => (mem_filter.mp hj).2.elim fun t ht => ?_
    have dv : Dvd.dvd (4^(i+2)) (m-1) := by
      rw [ht]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega : i+2 <= j+1)) _
    rw [hs, show i+2=(i+1)+1 by omega, pow_succ] at dv
    have impossible := Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 4^(i+1)) dv)
    omega
  exact (lt_or_gt_of_ne ne).elim (fun h => small h hi hj) (fun h => small h hj hi)

private def excludedPrefix (x H : Nat) : Finset Nat :=
  (range H).biUnion (excludedClass x)

private def excludedUpTo (x : Nat) : Finset Nat := (Icc 1 x).filter YoungExcluded

private theorem prefix_subset (x H : Nat) : excludedPrefix x H <= excludedUpTo x := by
  intro m hm
  refine (mem_biUnion.mp hm).elim fun i hi => ?_
  have data := mem_filter.mp hi.2
  exact mem_filter.mpr (And.intro data.1 (data.2.elim fun t ht =>
    Exists.intro (i+1) (Exists.intro t (And.intro (by omega) ht))))

private theorem excluded_tail (x H : Nat) : excludedUpTo x <=
    max (excludedPrefix x H) ((Icc 1 x).filter fun m => Dvd.dvd (4^(H+1)) (m-1)) := by
  intro m hm
  have data := mem_filter.mp hm
  refine data.2.elim fun h hh => hh.elim fun t ht => ?_
  by_cases le : h <= H
  . exact mem_union.mpr (Or.inl (mem_biUnion.mpr (Exists.intro (h-1) (And.intro
      (mem_range.mpr (by omega)) (mem_filter.mpr (And.intro data.1
        (Exists.intro t (by rw [Nat.sub_add_cancel ht.1]; exact ht.2))))))))
  . exact mem_union.mpr (Or.inr (mem_filter.mpr (And.intro data.1 (by
      rw [ht.2]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega : H+1 <= h)) _))))

private theorem excludedPrefix_density (H : Nat) :
    Tendsto (fun x : Nat => ((excludedPrefix x H).card : Real)/x) atTop
      (nhds (1/24 - 1/(24*(4 : Real)^H))) := by
  have finite : (range H).sum (fun i => (1 : Real)/(8*4^(i+1))) = 1/24 - 1/(24*4^H) := by
    induction H with
    | zero => norm_num
    | succ H ih =>
      rw [sum_range_succ, ih, pow_succ]
      have h : (4 : Real)^H > 0 := by positivity
      field_simp [h.ne']
      ring
  rw [<- finite]
  have lim (i : Nat) : Tendsto (fun x : Nat => ((excludedClass x i).card : Real)/x) atTop
      (nhds (1/(8*(4 : Real)^(i+1)))) := by
    simpa only [excludedClass_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      (progression_density (a := 4^(i+1)+1) (d := 8*4^(i+1)) (by positivity) (by positivity))
  convert (tendsto_finsetSum _ (fun i _ => lim i)) using 1
  funext x
  rw [excludedPrefix, card_biUnion (fun _ _ _ _ ne => excludedClass_disjoint x ne),
    Nat.cast_sum, sum_div]

private theorem excluded_density : Tendsto (fun x : Nat => ((excludedUpTo x).card : Real)/x)
    atTop (nhds (1/24)) := by
  apply Metric.tendsto_nhds.2
  intro eps ep
  have decay : Tendsto (fun H : Nat => 1/((4 : Real)^H)) atTop (nhds 0) := by
    simpa only [one_div, inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : Real) <= 1/4) (by norm_num : (1/4 : Real) < 1))
  have eventuallySmall := decay.eventually (eventually_lt_nhds (show (0 : Real) < eps/4 by positivity))
  refine (eventually_atTop.mp eventuallySmall).elim fun H smallH => ?_
  have powSmall := smallH H le_rfl
  have ppos : (0 : Real) < 4^H := by positivity
  have tailSmall : (1 : Real)/4^(H+1) < eps/4 := by
    rw [pow_succ]
    field_simp [ppos.ne'] at powSmall
    field_simp [ppos.ne']
    nlinarith
  have diffSmall : (1 : Real)/(24*4^H) < eps/4 := by
    field_simp [ppos.ne'] at powSmall
    field_simp [ppos.ne']
    nlinarith
  filter_upwards [(Metric.tendsto_nhds.1 (excludedPrefix_density H)) (eps/4) (by positivity),
    eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := Real)).eventually_gt_atTop (4/eps)] with x near xp large
  have xp' : (0 : Real) < x := by exact_mod_cast xp
  have oneSmall : (1 : Real)/x < eps/4 := by
    field_simp [ep.ne'] at large
    field_simp [xp'.ne']
    linarith
  let pref : Real := ((excludedPrefix x H).card : Real)/x
  let count : Real := ((excludedUpTo x).card : Real)/x
  have lo : pref <= count := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (prefix_subset x H))) xp'.le
  have hi : count <= pref + 1/(4^(H+1) : Real)+1/x := by
    have card : ((excludedUpTo x).card : Real) <= (excludedPrefix x H).card +
        (((Icc 1 x).filter fun m => Dvd.dvd (4^(H+1)) (m-1)).card : Real) := by
      exact_mod_cast (card_le_card (excluded_tail x H)).trans (card_union_le _ _)
    have tail := tail_card (4^(H+1)) x
    push_cast at tail
    have scaled := div_le_div_of_nonneg_right (card.trans (add_le_add le_rfl tail)) xp'.le
    convert scaled using 1
    unfold pref
    field_simp [xp'.ne', ppos.ne']
    ring
  rw [Real.dist_eq, abs_lt] at near
  change -(eps/4) < pref-(1/24-1/(24*(4 : Real)^H)) /\
    pref-(1/24-1/(24*(4 : Real)^H)) < eps/4 at near
  rw [Real.dist_eq, abs_lt]
  change -eps < count-1/24 /\ count-1/24 < eps
  constructor <;> linarith [near.1, near.2, show (0 : Real) <= 1/(24*4^H) by positivity]

/-- The admissible odd integers have relative natural density 11/12. -/
theorem young_admissible_density : Tendsto (fun x : Nat =>
    (((Icc 1 x).filter fun m => Odd m /\ YoungAdmissible m).card : Real) /
      (((Icc 1 x).filter Odd).card : Real)) atTop (nhds (11/12 : Real)) := by
  let odds (x : Nat) := (Icc 1 x).filter Odd
  let good (x : Nat) := (Icc 1 x).filter fun m => Odd m /\ YoungAdmissible m
  have oddlim : Tendsto (fun x : Nat => ((odds x).card : Real)/x) atTop (nhds (1/2)) := by
    have eq (x : Nat) : odds x = progression x 1 2 := by
      ext m
      simp only [odds, progression, mem_filter]
      apply and_congr_right
      intro _
      change (Exists fun k : Nat => m=2*k+1) <-> (Exists fun k : Nat => m=1+2*k)
      simp only [add_comm 1]
    simpa only [eq, Nat.cast_ofNat] using
      (progression_density (a := 1) (d := 2) (by decide) (by decide))
  have counts : Filter.Eventually (fun x : Nat => (odds x).card =
      (good x).card + (excludedUpTo x).card + 1) atTop := by
    filter_upwards [eventually_ge_atTop 1] with x xp
    have odd_excl {m : Nat} (h : YoungExcluded m) : Odd m /\ 1 < m := by
      refine h.elim fun k hk => hk.elim fun t ht => ?_
      have big : 4 <= 4^k := by simpa only [pow_one] using
        (Nat.pow_le_pow_right (by decide : 0 < 4) ht.1)
      have htwo : Dvd.dvd 2 (m-1) := by
        rw [ht.2]
        apply dvd_mul_of_dvd_left
        apply dvd_trans (by decide : Dvd.dvd 2 4)
        simpa only [pow_one] using Nat.pow_dvd_pow 4 ht.1
      have mp : 0 < m-1 := by rw [ht.2]; positivity
      have hmod := Nat.dvd_iff_mod_eq_zero.mp htwo
      exact And.intro (Nat.odd_iff.mpr (by omega)) (by omega)
    have decomp : odds x = max (max (good x) (excludedUpTo x)) {1} := by
      ext m
      simp only [odds, good, excludedUpTo, mem_filter, mem_union, mem_singleton]
      constructor
      . intro h
        by_cases eq : m = 1
        . exact Or.inr eq
        . by_cases exc : YoungExcluded m
          . exact Or.inl (Or.inr (And.intro h.1 exc))
          . exact Or.inl (Or.inl (And.intro h.1 (And.intro h.2
              (And.intro (by have := (mem_Icc.mp h.1).1; omega) exc))))
      . intro h
        rcases h with h | rfl
        . rcases h with h | h
          . exact And.intro h.1 h.2.1
          . exact And.intro h.1 (odd_excl h.2).1
        . exact And.intro (mem_Icc.mpr (And.intro le_rfl xp)) (by decide)
    have d1 : Disjoint (good x) (excludedUpTo x) := Finset.disjoint_left.mpr fun _ h1 h2 =>
      (mem_filter.mp h1).2.2.2 (mem_filter.mp h2).2
    have d2 : Disjoint (max (good x) (excludedUpTo x)) ({1} : Finset Nat) := by
      apply Finset.disjoint_left.mpr
      intro m hm one
      have eq := mem_singleton.mp one
      subst m
      exact (mem_union.mp hm).elim (fun h => (by omega : Not (1 < 1)) (mem_filter.mp h).2.2.1)
        (fun h => (by omega : Not (1 < 1)) (odd_excl (mem_filter.mp h).2).2)
    rw [decomp, card_union_of_disjoint d2, card_union_of_disjoint d1, card_singleton]
  have inv : Tendsto (fun x : Nat => (1 : Real)/x) atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := Real))
  have goodlim : Tendsto (fun x : Nat => ((good x).card : Real)/x) atTop (nhds (11/24)) := by
    have lim := (oddlim.sub excluded_density).sub inv
    rw [show (1/2 : Real) - 1/24 - 0 = 11/24 by norm_num] at lim
    exact lim.congr' (by
      filter_upwards [counts] with x h
      have hc : ((odds x).card : Real) = (good x).card + (excludedUpTo x).card + 1 := by
        exact_mod_cast h
      rw [hc]
      ring)
  have result := goodlim.div oddlim (by norm_num : Ne (1/2 : Real) 0)
  rw [show (11/24 : Real)/(1/2) = 11/12 by norm_num] at result
  refine result.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : Nat)] with x xp
  have xp' : (0 : Real) < x := by exact_mod_cast xp
  change (((good x).card : Real)/x)/(((odds x).card : Real)/x) =
    ((good x).card : Real)/(odds x).card
  by_cases h : (odds x).card = 0
  . simp [h]
  . have hc : (odds x).card > 0 := Nat.pos_of_ne_zero h
    have hc' : (0 : Real) < (odds x).card := by exact_mod_cast hc
    field_simp [xp'.ne', hc'.ne']

private theorem almostOdd_mono {F G : Nat -> Prop} (h : AlmostOdd F)
    (step : forall m, F m -> G m) : AlmostOdd G := by
  intro eps ep
  filter_upwards [h eps ep] with x bound
  change ((oddRejects F (Icc 1 x)).card : Real) <= eps*x at bound
  change ((oddRejects G (Icc 1 x)).card : Real) <= eps*x
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans bound
  intro m hm
  have data := mem_filter.mp hm
  exact mem_filter.mpr (And.intro data.1 (And.intro data.2.1 (fun fm => data.2.2 (step m fm))))

/-- The same integer estimate gives a tiling of real order 8*m. -/
theorem young_almost_odd_tiled (young : YoungDivisorEstimate) :
    AlmostOdd (fun m => YoungAdmissible m ->
      Quaternary (4*m) /\ Primes8p.Tiled (4*m)) :=
  almostOdd_mono (young_almost_odd young) fun _ q good =>
    And.intro (q good) (tiledOfQuaternary (q good))

end Young.SignedOrders
