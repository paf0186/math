import PrimeOrders.Primes.NEParameters
import PrimeOrders.Primes.Nonempty
import Eight.Young91Estimate

/- Losses in the higher moment and the restricted Parseval estimate.
   L denotes log X, H the block length and h the short length. -/
open Filter Real Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem short_enough {L h H Y v : Real} (one : 8 <= L) (hp : 0 < h)
    (v1 : 1 <= v) (room : L^13*h*v <= Y) (size : Y <= 2*H*L^4) :
    h <= H/4 := by
  have lp : 0 < L := by linarith
  have b : 8*h*L^4 <= 2*H*L^4 := by
    calc
      _ = (8*L^4)*h := by ring
      _ <= (L*L^4)*h := by gcongr
      _ = L^5*h := by ring
      _ <= L^13*h := by gcongr <;> linarith
      _ <= L^13*h*v := le_mul_of_one_le_right (by positivity) v1
      _ <= _ := room.trans size
  linarith [le_of_mul_le_mul_right b (by positivity : 0 < L^4)]

theorem energy_algebra {A B L l q h H Y v u t n e : Real}
    (ap : 0 < A) (bp : 0 < B) (lp : 0 < l) (lL : l <= L)
    (cap : q <= l) (hp : 0 < h) (pos : 0 < H) (yp : 0 < Y)
    (vp : 0 < v) (low : 1 / (4*l) <= u) (nn : 0 <= n) (tp : 0 <= t)
    (blocks : t*H <= 3*n) (size : Y <= 2*H*L^4) (room : L^13*h*v <= Y)
    (large : 192*A*B <= e*L) :
    A*q*l*h / (u^2*H) * (B*t*Y*v) <= e*n := by
  have p := lp.trans_le lL
  have up : 0 < u := lt_of_lt_of_le (by positivity) low
  have ul : 1/(4*L) <= u := (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans low
  have tH : t <= 3*n/H := by field_simp; exact blocks
  have yH : Y^2 <= (2*H*L^4)^2 := by gcongr
  calc
    _ <= A*L*L*h / ((1/(4*L))^2*H) * (B*(3*n/H)*Y*v) := by gcongr; exact cap.trans lL
    _ = (48*A*B*n*L^4*h*v/(Y*H^2))*Y^2 := by field_simp; ring
    _ <= (48*A*B*n*L^4*h*v/(Y*H^2))*(2*H*L^4)^2 := by gcongr
    _ = (192*A*B*n/(L*Y))*(L^13*h*v) := by field_simp; ring
    _ <= (192*A*B*n/(L*Y))*Y := by gcongr
    _ = (192*A*B)*(n/L) := by field_simp
    _ <= (e*L)*(n/L) := mul_le_mul_of_nonneg_right large (by positivity)
    _ = _ := by field_simp

theorem moment_room {X r k : Nat} {alpha beta h : Real}
    (grid : Grid .original X r) (hk : 2 <= k)
    (slack : log X^13 <= (r : Real)^(beta - (alpha + beta*(1/(k : Real)))))
    (hp : 0 < h) (short : h <= (r : Real)^alpha)
    (le : ((stage X r beta).h : Real) <= (stage X r beta).Y) :
    log X^13*h*((stage X r beta).h : Real)^(1/(k : Real)) <= (stage X r beta).Y := by
  have rp := grid_pos grid
  have rp' : (0 : Real) < r := by exact_mod_cast rp
  have kp : (0 : Real) < k := by exact_mod_cast (show 0 < k by omega)
  have ln := Real.log_natCast_nonneg X
  calc
    _ <= (r : Real)^(beta - (alpha + beta*(1/(k : Real)))) * (r : Real)^alpha *
        (stage X r beta).Y^(1/(k : Real)) := by gcongr
    _ = (r : Real)^beta := by
      change _ * ((r : Real)^beta)^(1/(k : Real)) = _
      rw [<- Real.rpow_mul rp'.le, <- Real.rpow_add rp', <- Real.rpow_add rp']
      congr 1
      ring

theorem ne_budget {N X : Nat} {s : Stage} {A B h e : Real} {k : Nat}
    (sz : Sized N s) (big : 2 <= log N) (long : log N <= s.h)
    (lx : log N <= log X) (hp : 0 < h)
    (ap : 0 < A) (bp : 0 < B) (bound : 192*A*B <= e*log X)
    (room : log X^13*h*(s.h : Real)^(1/(k : Real)) <= s.Y)
    (size : s.Y <= 2*s.h * log X^4) (low : 1 / (4*log N) <= rho s) :
    A*s.q*log N*h / ((rho s)^2*s.h) *
      (B*Removal.blocks N s.h*s.Y*(s.h : Real)^(1/(k : Real))) <= e*N := by
  have l : 0 < log N := by linarith
  have y : 0 < s.Y := by linarith [sz.lower]
  have sh : 0 < (s.h : Real) := by linarith
  have sum := (Removal.block_bounds (s := s) sz.hp
    (show s.h <= N by nlinarith [sz.short, sz.hp])).2
  exact energy_algebra ap bp l lx sz.small hp sh y (by positivity) low
    (by positivity) (by positivity) sum size room bound

end Young.PrimeOrders.Primes
