import PrimeOrders.Primes.Success

/- Uniform parameter checks for the cofactor blocks in the primes paper.
   The symbol r below is a dyadic scale, not a prime divisor. -/
open Filter Real
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem modulus_small : Filter.Eventually (fun X : Nat =>
    (modulus X : Real) <= log X / 2) atTop := by
  filter_upwards [modulus_growth 2 1 (by norm_num) (by norm_num), log_large 1] with X g h
  rw [Real.rpow_one] at g
  linarith [log_le_sub_one_of_pos (by linarith : 0 < log X)]

theorem even_quotient {X r : Nat} {d : Mode} (dx : Dyadic X) (g : Grid d X r) :
    Even (X/r) := by
  have larger : Dvd.dvd (2*r) X := by
    refine dx.elim fun i hi => ?_
    subst X
    refine g.1.elim fun j hj => ?_
    subst r
    have xp : 0 < 2^i := by positivity
    have le := grid_le xp g
    rw [<- pow_succ'] at le
    rw [<- pow_succ']
    exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  apply even_iff_two_dvd.mpr
  apply (Nat.mul_dvd_mul_iff_left (grid_pos g)).mp
  rw [Nat.mul_div_cancel' (grid_dvd dx g), mul_comm]
  exact larger

theorem grid_logs {X r : Nat} {d : Mode} (xp : 0 < X) (g : Grid d X r) :
    log (2*(r : Real)) <= log X / 10 /\ log r <= log X / 10 := by
  have rp := grid_pos g
  have p : (0 : Real) < r := by exact_mod_cast rp
  have b := log_le_log (by positivity) g.2.2
  rw [Real.log_rpow (by positivity)] at b
  have l : log r <= log (2*(r : Real)) := log_le_log p (by linarith)
  constructor <;> linarith

theorem cofactor_log {X r : Nat} {d : Mode} (xp : 0 < X) (g : Grid d X r)
    {N : Real} (near : (X : Real) / r <= 2*N) :
    0 < N /\ log X / 2 <= log N := by
  have rp := grid_pos g
  have x : (0 : Real) < X := by exact_mod_cast xp
  have n : 0 < N := by linarith [show (0 : Real) < X / (r : Real) by positivity]
  have le : (X : Real) <= (2*r : Real)*N := by
    field_simp at near
    linarith
  have b := log_le_log x le
  rw [log_mul (by positivity) n.ne'] at b
  exact And.intro n (by linarith [(grid_logs xp g).1, Real.log_natCast_nonneg X])

theorem cofactor_large (A : Real) : Filter.Eventually (fun X : Nat =>
    forall (d : Mode) (r : Nat), Grid d X r -> A <= (X : Real)/r) atTop := by
  filter_upwards [log_large (2*A), eventually_gt_atTop 0] with X big xp d r g
  have rp := grid_pos g
  have pos : 0 < (X : Real)/r := by positivity
  have aux := cofactor_log xp g (N := (X : Real)/r) (by linarith)
  linarith [log_le_sub_one_of_pos pos]

theorem quotient_large (A : Nat) : Filter.Eventually (fun X : Nat =>
    forall (d : Mode) (r : Nat), Grid d X r -> Dvd.dvd r X -> A <= X/r) atTop := by
  filter_upwards [cofactor_large A] with X h d r g dv
  have rp := grid_pos g
  suffices hh : (A : Real) <= ((X/r : Nat) : Real) from Nat.cast_le.mp hh
  rw [Nat.cast_div dv (by positivity)]
  exact h d r g

theorem lower_y {L beta : Real} {r a : Nat} (big : 1 <= L)
    (hb : 1/100 <= beta) (h : L^(a*100) <= (r : Real)) :
    L^a <= (r : Real)^beta := by
  have one : 1 <= L^(a*100) := by simpa using (show L^0 <= L^(a*100) by gcongr; omega)
  calc
    _ = (L^(a*100))^(1/100 : Real) := by
      rw [pow_mul, <- Real.rpow_natCast_mul (by positivity : 0 <= L^a)]
      norm_num
    _ <= (r : Real)^(1/100 : Real) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ <= _ := rpow_le_rpow_of_exponent_le (one.trans h) hb

theorem floor_bound {L y : Real} (big : 2 <= L) {a : Nat} (lower : L^(a+5) <= y) :
    L^a <= (Nat.floor (y/L^4) : Real) := by
  have lp : 0 < L := by linarith
  have one : 1 <= L^a := by simpa using (show L^0 <= L^a by gcongr <;> linarith)
  have lo : 2*L^a <= y/L^4 := by
    field_simp
    apply le_trans _ lower
    calc
      _ <= L*L^(a+4) := by rw [mul_assoc, <- pow_add]; gcongr
      _ = _ := by ring
  linarith [Nat.lt_floor_add_one (y/L^4)]

theorem stage_length {X r a : Nat} {beta : Real} (big : 2 <= log X)
    (hb : 1/100 <= beta) (lower : log X^((a+5)*100) <= (r : Real)) :
    log X^a <= (stage X r beta).h :=
  floor_bound big (lower_y (by linarith) hb lower)

theorem stage_bounds {X r : Nat} {beta : Real} (big : 1024 <= log X)
    (g : Grid .extended X r) (hb : 1/100 <= beta) :
    log X^35 <= (stage X r beta).h /\
    10*((stage X r beta).h : Real) <= (stage X r beta).Y /\
    (stage X r beta).Y <= 2*(stage X r beta).h * log X^4 := by
  let s := stage X r beta
  have lp : 0 < log X := by linarith
  have low : log X^35 <= s.h := stage_length (by linarith) hb g.2.1
  have one : (1 : Real) <= s.h := le_trans (by simpa using (show log X^0 <= log X^35 by gcongr <;> linarith)) low
  have y : 0 <= s.Y := by unfold s stage; dsimp; positivity
  have floor : (s.h : Real) <= s.Y/log X^4 := Nat.floor_le (by positivity)
  have top : s.Y/log X^4 < (s.h : Real)+1 := Nat.lt_floor_add_one _
  refine And.intro low (And.intro ?_ ?_)
  . have l4 : 10 <= log X^4 := by
      have t : log X^1 <= log X^4 := by gcongr <;> linarith
      rw [pow_one] at t
      linarith
    change 10*(s.h : Real) <= s.Y
    field_simp at floor
    nlinarith
  . change s.Y <= 2*(s.h : Real)*log X^4
    field_simp at top
    nlinarith [mul_le_mul_of_nonneg_right one (pow_nonneg lp.le 4)]

theorem sized_stage : Filter.Eventually (fun X : Nat =>
    forall (r : Nat) (beta : Real), Grid .extended X r ->
      1/100 <= beta -> beta < 1/14 ->
      forall N : Nat, (X : Real)/r <= 2*N -> Sized N (stage X r beta)) atTop := by
  filter_upwards [modulus_small, log_large 1024, eventually_gt_atTop 0]
    with X small big xp r beta g hb cap N near
  let s := stage X r beta
  have lo := cofactor_log xp g near
  have np := lo.1
  have l := lo.2
  have rp : (0 : Real) < r := by exact_mod_cast grid_pos g
  have m : (s.q : Real) <= log N := small.trans l
  have h := stage_bounds big g hb
  have hp : (1 : Real) <= s.h := le_trans (by simpa using (show log X^0 <= log X^35 by gcongr <;> linarith)) h.1
  have low : 10*(s.h : Real) <= s.Y := h.2.1
  have hi : s.Y <= 2*(s.h : Real)*log X^4 := h.2.2
  have y : 1 <= s.Y := by linarith
  have scale : s.Y^10 <= (N : Real) := by
    apply (Real.log_le_log_iff (by positivity) np).mp
    rw [log_pow]
    change (10 : Nat) * log ((r : Real)^beta) <= _
    rw [Real.log_rpow rp]
    have b := mul_le_mul_of_nonneg_right cap.le (Real.log_natCast_nonneg r)
    push_cast
    linarith [(grid_logs xp g).2]
  refine { dy := modulus_dyadic X
           qx := Nat.cast_le.mp (m.trans (by linarith [log_le_sub_one_of_pos np]))
           small := m
           hp := Nat.cast_le.mp (by simpa using hp : ((1 : Nat) : Real) <= s.h)
           lower := low
           scale := scale
           short := ?_
           upper := ?_ }
  . have sh : 100*(s.h : Real)^2 <= (N : Real) := by
      calc
        _ = (10*(s.h : Real))^2 := by ring
        _ <= s.Y^2 := by gcongr
        _ <= s.Y^10 := by gcongr; norm_num
        _ <= _ := scale
    exact_mod_cast sh
  . change s.Y <= (s.h : Real)*log N^5
    have l0 : 0 < log X := by linarith
    have n0 : 0 < log N := by linarith
    calc
      _ <= 2*(s.h : Real)*(2*log N)^4 := hi.trans (by gcongr; linarith)
      _ = 32*((s.h : Real)*log N^4) := by ring
      _ <= log N*((s.h : Real)*log N^4) := by gcongr; linarith
      _ = _ := by ring

end Young.PrimeOrders.Primes
