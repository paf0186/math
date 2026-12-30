import Package.Hits
import PrimeOrders.Primes.Matrix
import PrimeOrders.Primes.Success
import Signed
import ThreeSquaresLib.Main

/-! The signed fill for successful divisor tests in Farrell 2612.11821,
Sections 5 and 9.1, and Young 2612.10047, Section 8. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.SignedOrders
open Eight Eight.Rows.Signed PrimeOrders PrimeOrders.Primes

/-- The modulus in a set of dimensions divides the order parameter. -/
theorem gap_dvd {X k start n e u Q : Nat} (d : Dimensions X k start n e u Q) :
    Dvd.dvd (Eight.M k) (n+u) := by
  cases d.multiple with
  | intro j hj =>
    refine Exists.intro (j*e) ?_
    rw [<- d.order, hj]
    unfold Eight.M
    ring

/-- Legendre's obstruction is absent in each safe cofactor class. -/
theorem threeSquares_of_safe {n u : Nat} (safe : Safe n) (h : Dvd.dvd 64 (n+u)) :
    ThreeSquares (u+1) := by
  apply (_root_.ThreeSquares.sum_three_sq_iff _).2
  intro bad
  cases bad with
  | intro a bad =>
    cases bad with
    | intro t ht =>
      rw [Safe] at safe
      have hmod := Nat.dvd_iff_mod_eq_zero.mp h
      by_cases ha : a = 0
      . subst a
        norm_num at ht
        omega
      by_cases ha1 : a = 1
      . subst a
        norm_num at ht
        omega
      by_cases ha2 : a = 2
      . subst a
        norm_num at ht
        omega
      have hd : Dvd.dvd 64 (4^a) := Nat.pow_dvd_pow 4 (by omega : 3 <= a)
      have hd' := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hd (8*t+7))
      omega

/-- The short-interval test with the common packet exponent supplied explicitly. -/
def cofactorStage (X R k : Nat) : Stage :=
  Stage.mk (Eight.M k) (standard X R).h (standard X R).Y

/-- Both divisor grids leave room for the signed fill, with the short-interval
    exponent 1/100 of Young 2612.10047, Section 8. -/
theorem eventually_quaternary_of_pass (k : Nat -> Nat)
    (hk : forall X, 2 <= k X) (pk : forall X, Packets (4*X) (k X))
    (growth : Filter.Eventually (fun X : Nat =>
      256*(Eight.M (k X) : Real) <= Real.log (Real.log X)) atTop) :
    Filter.Eventually (fun X : Nat => forall {d : Mode} {R n r : Nat},
      InScale d X r R -> X/R/2 <= n -> n <= 2*(X/R) -> Odd n ->
      pass (cofactorStage X R (k X)) n ->
      (forall u : Nat, Dvd.dvd (Eight.M (k X)) (n+u) -> ThreeSquares (u+1)) ->
      H (4*r) -> Quaternary (4*n*r)) atTop := by
  refine quaternary.elim fun C build => ?_
  let start : Nat := 10 + Nat.ceil (Real.exp 10)
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [eventually_ge_atTop 1, log_large 1024, log_large (start : Real),
    growth, both_grids,
    inf.eventually (PrimesReview.log_pow_le_rpow 17 ((1+5*(2*C) : Nat) : Real)
      (by norm_num : (0 : Real) < 1-14*(1/100)))] with X xp big hs small grids save
  intro d R n r scale lower upper odd ok gap seed
  have grid := grids d R scale.1
  let z := Real.log X
  let y := (R : Real)^(1/100 : Real)
  let h := (standard X R).h
  have zp : 0 < z := by dsimp [z]; linarith
  have block := MatrixWidth.block big (by norm_num : (1/100 : Real) <= 1/100)
    (by norm_num) (r := R) grid.2.1
  have long : z <= h := block.1
  have short : 100*h <= R := block.2.1
  have hp : 0 < h := Nat.cast_pos.mp (zp.trans_le long)
  have enough : start <= h := Nat.cast_le.mp (hs.trans long)
  have minimum : 256*Eight.M (k X) <= h := by
    have bound := small.trans ((Real.log_le_sub_one_of_pos zp).trans
      ((sub_le_self _ zero_le_one).trans long))
    exact_mod_cast bound
  have sqr := MatrixWidth.square xp grid
  have rx : R <= X/R := (Nat.le_div_iff_mul_le (grid_pos grid)).mpr (by rwa [<- sq])
  have sh : 100*h^2 <= X := by
    rw [sq] at sqr
    rw [sq, <- mul_assoc]
    exact (Nat.mul_le_mul short (by omega : h <= R)).trans sqr
  have div := Nat.div_le_self X R
  have far : 5*h+3 <= n := by omega
  have limit : n+5*h <= 8*X := by omega
  refine (MatrixWidth.dimensions (k := k X) big hp sh enough minimum block.2.2.1
    far limit odd ok).elim fun e he => he.elim fun u hu => hu.elim fun Q hQ => ?_
  have s10 : 10 <= start := Nat.le_add_right 10 _
  have prime := hQ.1.prime.two_le
  have dims : Dimensions (4*X) (k X) 10 n e u Q :=
    { hQ.1 with enough := s10.trans hQ.1.enough, limit := by omega }
  have exp_le : Real.exp 10 <= (u : Real) := by
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr ((Nat.le_add_left _ 10).trans hQ.1.enough)
  have logU : 10 <= Real.log u :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le exp_le)).mpr exp_le
  have bound := MatrixWidth.cost (C := 2*C) zp block.2.2.2 (by norm_num) small save hQ.2
  have fit : C*(B (k X))^3*(D (k X)*e)^14 <= r := calc
    _ = (2*C)*(B (k X))^2*(D (k X)*e)^14*2^(k X) := by
      rw [show (B (k X))^3 = (B (k X))^2*(2^(k X)*2) by
        rw [pow_succ, <- pow_succ]; rfl]
      ring
    _ <= (1+5*(2*C))*(B (k X))^2*(D (k X)*e)^14*2^(k X) := by gcongr; omega
    _ <= R := bound
    _ <= r := scale.2.1.le
  exact build (hk X) (pk X) dims logU (gap u (gap_dvd dims)) fit seed

/-- A divisor in the block gives the two cofactor bounds for the matrix test. -/
theorem cofactor_bounds {d : Mode} {X m r R : Nat} (dx : Dyadic X) (lo : X <= m)
    (hi : m <= 2*X) (scale : InScale d X r R) (hr : Dvd.dvd r m) :
    X/R/2 <= m/r /\ m/r <= 2*(X/R) := by
  have Rp := grid_pos scale.1
  have fact := Nat.mul_div_cancel' hr
  have blocks := Nat.mul_div_cancel' (grid_dvd dx scale.1)
  have low : X/R <= 2*(m/r) := by
    apply Nat.le_of_mul_le_mul_left _ Rp
    calc
      _ = X := blocks
      _ <= r*(m/r) := by rwa [fact]
      _ <= 2*R*(m/r) := Nat.mul_le_mul_right _ scale.2.2
      _ = R*(2*(m/r)) := by ring
  refine And.intro (by omega) ?_
  apply Nat.le_of_mul_le_mul_left _ Rp
  calc
    R*(m/r) <= r*(m/r) := Nat.mul_le_mul_right _ scale.2.1.le
    _ <= 2*X := by rwa [fact]
    _ = R*(2*(X/R)) := by rw [mul_left_comm, blocks]

/-- Every sufficiently large eligible hit gives a fourth-root Hadamard order. -/
theorem of_hit : Filter.Eventually (fun b : Nat => forall m : Nat,
    Odd m -> Hit b m -> Quaternary (4*m)) atTop := by
  have growth := modulus_growth 256 1 (by norm_num) (by norm_num)
  have compute := eventually_quaternary_of_pass packetIndex
    (fun X => (Classical.choose_spec (Eight.commonPackets (8*X))).1)
    (fun X n hn nx => packets X n hn (by omega))
    (by simpa only [modulus, Real.rpow_one] using growth)
  refine (eventually_atTop.mp ((fits matrix_width).and compute)).elim fun a ready => ?_
  filter_upwards [eventually_ge_atTop a] with b ab m odd hit
  cases hit with
  | intro X hx =>
    refine hx.2.2.2.2.elim fun r hr => hr.2.2.elim fun R hs => ?_
    have mem := mem_filter.mp hr.1
    have bounds := cofactor_bounds hx.1 hx.2.2.1 hx.2.2.2.1.le hs.1 hr.2.1
    have fact := Nat.mul_div_cancel' hr.2.1
    have on : Odd (m/r) := (Nat.odd_mul.mp (show Odd (r*(m/r)) by rwa [fact])).2
    have fill := eligible_fill (fun Y byY => (ready Y (ab.trans byY)).1) .extended X r mem.1
    have q := (ready X (ab.trans hx.2.1)).2 hs.1 bounds.1 bounds.2 on hs.2
      (fun u h => threeSquares_of_safe mem.2 (dvd_trans
        (by rw [Eight.modulus_pow]; exact Nat.pow_dvd_pow 2 (by omega : 6 <= 7+72*B (packetIndex X))) h)) fill
    convert q using 1
    calc
      4*m = 4*(r*(m/r)) := by rw [fact]
      _ = 4*(m/r)*r := by ring

end Young.SignedOrders
