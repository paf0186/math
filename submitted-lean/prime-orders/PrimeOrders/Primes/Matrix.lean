import PrimeOrders.Primes.Grids
import Eight.PrimeWitness
import Eight.FromRows
import Eight.FinishRows

/- Young 2612.10047, Theorem 2.1 and Section 8. The packet cutoff is
   8*X throughout, including for the shortest blocks of the extended grid. -/
open Filter Finset
namespace Young.PrimeOrders.Primes
open Young.Eight

namespace MatrixWidth

set_option maxRecDepth 8192 in
/-- The lower cutoff gives room to round down the block length. -/
theorem block {z beta : Real} {r : Nat} (big : 1024 <= z)
    (lo : 1/100 <= beta) (hi : beta < 1/14) (cut : z^4000 <= r) :
    let y := (r : Real)^beta
    let h := Nat.floor (y / z^4)
    z <= (h : Real) /\ 100*h <= r /\ (h : Real)*z^4 <= y /\ z <= (r : Real) := by
  intro y h
  have z1 : 1 <= z := by linarith
  have zp : 0 < z := by linarith
  have zr : z <= (r : Real) := by
    apply le_trans _ cut
    simpa only [pow_one] using (show z^1 <= z^4000 by gcongr; decide)
  have r1 := z1.trans zr
  have yp : 0 <= y := Real.rpow_nonneg (Nat.cast_nonneg r) _
  have yr : y <= (r : Real) := Real.rpow_le_self_of_one_le r1 (by linarith)
  have yl : z^6 <= y := by
    calc
      _ <= z^40 := by gcongr; decide
      _ = (z^4000)^(1/100 : Real) := by
        rw [<- Real.rpow_natCast_mul zp.le,
          show (4000 : Nat)*(1/100 : Real) = ((40 : Nat) : Real) by norm_num, Real.rpow_natCast]
      _ <= (r : Real)^(1/100 : Real) := Real.rpow_le_rpow (by positivity) cut (by norm_num)
      _ <= y := Real.rpow_le_rpow_of_exponent_le r1 lo
  have low : z^2 <= y / z^4 := by
    field_simp
    exact yl
  have floor := Nat.lt_floor_add_one (y / z^4)
  change y / z^4 < (h : Real) + 1 at floor
  have lower : z <= (h : Real) := by
    have sq := mul_le_mul_of_nonneg_right (by linarith : 2 <= z) zp.le
    linarith only [sq, low, floor, big]
  have upper : (h : Real)*z^4 <= y := by
    have a : (h : Real) <= y / z^4 := Nat.floor_le (by positivity)
    field_simp at a
    exact a
  have p4 : 100 <= z^4 := by
    have t : z^1 <= z^4 := by gcongr; decide
    rw [pow_one] at t
    linarith
  have short : (h : Real)*100 <= r :=
    (mul_le_mul_of_nonneg_left p4 (Nat.cast_nonneg h)).trans (upper.trans yr)
  rw [mul_comm] at short
  exact And.intro lower (And.intro (by exact_mod_cast short) (And.intro upper zr))

/-- The grid upper bound puts the cofactor scale above r. -/
theorem square {X r : Nat} (xp : 1 <= X) (grid : Grid .extended X r) : r^2 <= X := by
  have x1 : (1 : Real) <= X := by exact_mod_cast xp
  have root := grid.2.2.trans (Real.rpow_le_rpow_of_exponent_le x1
    (by norm_num : (1/10 : Real) <= 1/2))
  rw [<- Real.sqrt_eq_rpow] at root
  have le : (r : Real) <= Real.sqrt X := by linarith
  exact_mod_cast (Real.le_sqrt (Nat.cast_nonneg r) (Nat.cast_nonneg X)).mp le

/-- Apart from the factor r^(14*beta), the width and the packet cost
    at most (1+5*C) times the seventeenth power of log log X. -/
theorem cost {r k C e : Nat} {z beta : Real}
    (zp : 0 < z) (zr : z <= (r : Real)) (hi : beta < 1/14)
    (small : 256*(Eight.M k : Real) <= Real.log z)
    (save : ((1+5*C : Nat) : Real)*Real.log z^17 <= z^(1-14*beta))
    (ec : (e : Real) <= 2*(r : Real)^beta) :
    (1+5*C)*(B k)^2*(D k*e)^14 * 2^k <= r := by
  let t := Real.log z
  have rp := zp.trans_le zr
  have md := Eight.Primes.modulus_bounds k
  have dc : (D k : Real) <= Eight.M k := Nat.cast_le.mpr md.2.1
  have mc : (Eight.M k : Real) <= t := by unfold t; linarith
  have tn : 0 <= t := (Nat.cast_nonneg _).trans mc
  have b := (Nat.cast_le.mpr md.2.2.1).trans mc
  have w := (Nat.cast_le.mpr md.2.2.2.1).trans mc
  have de : ((D k*e : Nat) : Real) <= t*(r : Real)^beta := by
    rw [Nat.cast_mul]
    calc
      _ <= D k * (2*(r : Real)^beta) := mul_le_mul_of_nonneg_left ec (Nat.cast_nonneg _)
      _ = (2*(D k : Real)) * (r : Real)^beta := by ring
      _ <= _ := mul_le_mul_of_nonneg_right (by unfold t; linarith) (by positivity)
  have saving := save.trans (Real.rpow_le_rpow zp.le zr (by linarith))
  suffices a : (((1+5*C)*(B k)^2*(D k*e)^14 * 2^k : Nat) : Real) <= r from Nat.cast_le.mp a
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  calc
    _ <= ((1+5*C : Nat) : Real)*t^2*(t*(r : Real)^beta)^14*t := by gcongr
    _ = ((1+5*C : Nat) : Real)*t^17*((r : Real)^beta)^14 := by ring
    _ <= (r : Real)^(1-14*beta)*((r : Real)^beta)^14 :=
      mul_le_mul_of_nonneg_right saving (by positivity)
    _ = r := by
      rw [<- Real.rpow_mul_natCast rp.le, <- Real.rpow_add rp,
        show 1-14*beta + beta*(14 : Nat) = 1 by push_cast; ring, Real.rpow_one]

/-- Convert the interval and congruence data into Young's dimensions.
    As in Eight.Primes.dimensions, an auxiliary prime supplies the outer
    factor of Test. Only the bound on n + u survives in Dimensions. -/
theorem dimensions {X k start n h : Nat} {y : Real}
    (big : 1024 <= Real.log X) (hp : 0 < h) (short : 100*h^2 <= X)
    (enough : start <= h) (small : 256*Eight.M k <= h)
    (room : h*Real.log X^4 <= y)
    (far : 5*h+3 <= n) (limit : n+5*h <= 8*X)
    (odd : Odd n) (ok : pass (Stage.mk (Eight.M k) h y) n) :
    Exists fun e => Exists fun u => Exists fun Q =>
      Dimensions (8*X) k start n e u Q /\ (e : Real) <= 2*y := by
  refine ok.elim fun p hpw => hpw.2.elim fun e he => ?_
  have w := mem_filter.mp hpw.1
  have i := mem_Ioc.mp w.1
  change base h n < p /\ p <= base h n+h at i
  have rem := Nat.div_add_mod n h
  have modh := Nat.mod_lt n hp
  have off : base h n + (4*h+1) = h*(n/h) := by unfold base; omega
  have lo : p <= 2*n-1 := by omega
  have extra := mem_filter.mp he.1
  have bounds := mem_Ioc.mp extra.1
  change Nat.floor y < e /\ e <= Nat.floor (2*y) at bounds
  have z1 : 1 <= Real.log X := by linarith
  have lg : 1024 <= Real.log X^4 := by
    have a : Real.log X^1 <= Real.log X^4 := by gcongr; decide
    rw [pow_one] at a
    exact big.trans a
  have ybig : 1024 <= y := by
    have h1 : (1 : Real) <= h := by exact_mod_cast hp
    apply le_trans _ room
    simpa only [one_mul] using mul_le_mul h1 lg (by norm_num) (by positivity)
  have yn : 0 <= y := by linarith
  have el := (Nat.floor_lt yn).mp bounds.1
  have eu := (Nat.cast_le.mpr bounds.2).trans (Nat.floor_le (by positivity))
  have e2 : 2 < e := by exact_mod_cast (show (2 : Real) < e by linarith)
  have rr := Eight.Primes.room (k := k) hp short big (room.trans el.le)
  have dvd := Eight.Primes.divides (k := k) lo w.2.2 extra.2 e2 he.2
  have mp := lt_of_lt_of_le (Eight.Primes.modulus_bounds k).1
    (Eight.Primes.modulus_bounds k).2.1
  let b := (1+5*0)*(B k)^2*(D k*e)^14 * 2^k
  refine (Nat.exists_prime_gt_modEq_one (b+2) mp.ne').elim fun q hq => ?_
  have gt := hq.2.1
  have pr := hq.1
  have t : Test (8*X+q) k start 0 (q*n) q n e p h :=
    { factor := rfl
      odd := (pr.odd_of_ne_two (by omega)).mul odd
      primeR := pr
      limitR := by omega
      residue := (Nat.modEq_iff_dvd' pr.one_le).mp hq.2.2.symm
      primeE := extra.2
      bigE := e2
      primeP := w.2.1
      lower := by omega
      upper := by omega
      divisor := dvd
      block := hp
      far := far
      limit := by omega
      enough := by omega
      minimum := by rw [(Eight.Primes.modulus_bounds k).2.2.2.2]; omega
      room := rr.1
      logRoom := rr.2
      fits := by change b <= q; omega }
  refine t.dimensions.elim fun Q d => ?_
  exact Exists.intro e (Exists.intro (n-1-p) (Exists.intro Q
    (And.intro { d with limit := by omega } eu)))

end MatrixWidth

/-- The width from Young 2612.10047, Theorem 2.1, fits throughout the
    extended grid for each fixed exponent in the stated range. -/
theorem matrix_width : MatrixWidth := by
  intro beta lo hi
  refine (assembly squareFactors finishRows).elim fun start h => h.elim fun C build => ?_
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  have gap : 0 < 1-14*beta := by linarith
  filter_upwards [eventually_ge_atTop 1, inf.eventually_ge_atTop 1024,
    inf.eventually_ge_atTop (start : Real), packetGrowth 256 1 (by norm_num) (by norm_num),
    inf.eventually (PrimesReview.log_pow_le_rpow 17 ((1+5*C : Nat) : Real) gap)]
    with X xp big ss growth save r grid _dvd
  refine fun n lower upper odd ok => ?_
  change 1024 <= Real.log X at big
  change (start : Real) <= Real.log X at ss
  let k := packetIndex X
  let h := (stage X r beta).h
  have pk := Classical.choose_spec (commonPackets (8*X))
  have small := growth k pk.2.1
  rw [Real.rpow_one] at small
  have zp : 0 < Real.log X := by linarith
  have block := MatrixWidth.block big lo hi (r := r) grid.2.1
  have long : Real.log X <= h := block.1
  have short : 100*h <= r := block.2.1
  have hp : 0 < h := Nat.cast_pos.mp (zp.trans_le long)
  have enough : start <= h := Nat.cast_le.mp (ss.trans long)
  have minimum : 256*Eight.M k <= h := by
    have a : 256*(Eight.M k : Real) <= h := small.trans
      ((Real.log_le_sub_one_of_pos zp).trans ((sub_le_self _ zero_le_one).trans long))
    exact_mod_cast a
  have sqr := MatrixWidth.square xp grid
  have rx : r <= X/r := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr
    (by rwa [<- sq])
  have sh : 100*h^2 <= X := by
    rw [sq] at sqr
    rw [sq, <- mul_assoc]
    exact (Nat.mul_le_mul short (by omega : h <= r)).trans sqr
  have div := Nat.div_le_self X r
  have far : 5*h+3 <= n := by omega
  have limit : n+5*h <= 8*X := by omega
  refine (MatrixWidth.dimensions (k := k) big hp sh enough minimum block.2.2.1 far limit odd ok).elim
    fun e he => he.elim fun u hu => hu.elim fun Q hQ => ?_
  have bound := MatrixWidth.cost (C := C) zp block.2.2.2 hi small save hQ.2
  refine (hQ.1.otherWidth pk.1 pk.2.2 build).elim fun d hd => ?_
  exact Exists.intro d (And.intro hd.1 (And.intro hd.2.2
    ((Nat.mul_le_mul_right _ hd.2.1).trans bound)))

end Young.PrimeOrders.Primes
