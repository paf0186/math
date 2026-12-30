import Eight.PrimeCofactors
import Eight.Reduction

/- Young 2612.10047, Section 8. The cofactor interval has lower end N.
We can use polynomial powers of log N since we only need a single
power of logarithmic saving. -/
open Filter Finset
noncomputable section
namespace Young.Eight.Primes
open PrimeOrders

def scale (N k : Nat) : Stage :=
  let z := Real.log N
  let h := Nat.ceil (z^200)
  { q := M k, h := h, Y := h * z^4 }

theorem dyadic (k : Nat) : Dyadic (M k) := by
  have gg : g k = 2^(4*(6*B k)) := by rw [pow_mul]; rfl
  refine Exists.intro (1+4*(6*B k)+(6+4*(6*B k))+4*(6*B k)) ?_
  unfold M D G
  rw [gg, pow_add, pow_add, pow_add, pow_add]
  norm_num

theorem scale_long (N k : Nat) : Real.log N ^ 200 <= (scale N k).h :=
  Nat.le_ceil _

set_option maxRecDepth 4096 in
theorem scale_cap {N : Nat} (k : Nat) (big : 1024 <= Real.log N) :
    ((scale N k).h : Real) <= Real.log N ^ 201 := by
  let z := Real.log N
  have z1 : 1 <= z := by unfold z; linarith
  have hi := Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0 <= z) 200)
  change ((scale N k).h : Real) < z^200+1 at hi
  change _ <= z^201
  rw [show 201 = 200 + 1 by decide, pow_succ]
  have zz : 2 <= z := by unfold z; linarith
  nlinarith only [show 1 <= z^200 by simpa using (show z^0 <= z^200 by gcongr; decide), hi,
    mul_le_mul_of_nonneg_left zz (by positivity : 0 <= z^200)]

theorem scale_y {N : Nat} (k : Nat) (big : 1024 <= Real.log N) :
    (scale N k).Y <= Real.log N ^ 205 := by
  change ((scale N k).h : Real) * Real.log N ^ 4 <= _
  rw [show 205 = 201 + 4 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right (scale_cap k big) (by positivity)

theorem small_logs (a : Nat) : Filter.Eventually (fun t : Real =>
    Real.log t ^ a <= t) atTop := by
  have o := (isLittleO_log_rpow_rpow_atTop (a : Real)
    (by norm_num : (0 : Real) < 1)).bound (by norm_num : (0 : Real) < 1)
  filter_upwards [o, eventually_ge_atTop 1] with t ht t1
  have := Real.log_nonneg t1
  simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg
    (show 0 <= Real.log t ^ a by positivity), Real.norm_of_nonneg
    (show 0 <= t by linarith), one_mul] using ht

set_option maxRecDepth 4096 in
theorem scale_size {N k : Nat} (big : 1024 <= Real.log N)
    (poly : Real.log N ^ 3000 <= N) (small : (M k : Real) <= Real.log N) :
    Sized N (scale N k) := by
  let z := Real.log N
  have z1 : 1 <= z := by unfold z; linarith
  have zp : 0 < z := by linarith
  have zle : z <= (N : Real) := by
    apply le_trans _ poly
    change z <= z^3000
    simpa using (show z^1 <= z^3000 by gcongr; decide)
  have hp := Nat.ceil_pos.mpr (pow_pos zp 200)
  change 0 < (scale N k).h at hp
  refine { dy := dyadic k
           qx := Nat.cast_le.mp (small.trans zle)
           small := small
           hp := hp
           short := ?_
           lower := ?_
           upper := ?_
           scale := ?_ }
  . have short : 100 * ((scale N k).h : Real)^2 <= N := by
      calc
        _ <= z * (z^201)^2 := by
          gcongr
          . unfold z; linarith
          . exact scale_cap k big
        _ = z^403 := by ring
        _ <= z^3000 := by gcongr; decide
        _ <= _ := poly
    exact_mod_cast short
  . have p : 10 <= z^4 := by
      have := show z^1 <= z^4 by gcongr; decide
      rw [pow_one] at this
      unfold z at *
      linarith
    change _ <= ((scale N k).h : Real) * z^4
    rw [mul_comm 10]
    gcongr
  . change ((scale N k).h : Real) * z^4 <= _ * z^5
    gcongr
    decide
  . calc
      _ <= (z^205)^10 := by
        have y0 : 0 <= (scale N k).Y :=
          mul_nonneg (Nat.cast_nonneg (scale N k).h) (pow_nonneg zp.le 4)
        have y1 : (scale N k).Y <= z^205 := scale_y k big
        gcongr
      _ = z^2050 := by rw [<- pow_mul]
      _ <= z^3000 := by gcongr; decide
      _ <= _ := poly

theorem modulus_bounds (k : Nat) :
    0 < D k /\ D k <= M k /\ B k <= M k /\ 2^k <= M k /\
      8*g k*(G k)^2 = 256*M k := by
  have dp : 0 < D k := by unfold D G g; positivity
  have mp : 0 < M k := by unfold M; exact Nat.mul_pos dp (by unfold g; positivity)
  have b := Nat.le_of_dvd mp (B_dvd_M k)
  refine And.intro dp (And.intro (Nat.le_of_dvd mp (dvd_mul_right _ _))
    (And.intro ?_ (And.intro (by omega) ?_)))
  . rw [B, pow_succ, mul_comm]
    exact b
  . unfold M D G
    ring

end Young.Eight.Primes
