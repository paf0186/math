import Eight.Construction
import Eight.PacketGrowth
import Eight.PrimeMargins

/- Young 2612.10047, Section 8, with the original sizes of R, Y and h. -/
open Filter Real
namespace Young.Eight

/-- Y is the positive hundredth root of R. The assertion works for all
R in the stated range, including the powers of two. -/
structure Original (X k m R r n e p h : Nat) (Y : Real) : Prop where
  low : X <= m
  high : m <= 2*X
  odd : Odd m
  scaleLow : exp (log X ^ (9/10 : Real)) <= R
  scaleHigh : (2*R)^10 <= X
  pos : 0 < Y
  root : Y^100 = R
  block : h = Nat.floor (Y / log X ^ 4)
  factor : m = r*n
  primeR : r.Prime
  lowerR : R < r
  upperR : r <= 2*R
  residue : Dvd.dvd (M k) (r-1)
  primeE : e.Prime
  lowerE : Y < e
  upperE : (e : Real) <= 2*Y
  primeP : p.Prime
  lowerP : h*(n/h) <= p+4*h
  upperP : p+3*h < h*(n/h)
  divisor : Dvd.dvd (M k*e) (2*n-1-p)

def SectionEight : Prop :=
  Filter.Eventually (fun X : Nat => Exists fun k => 2 <= k /\
    k+1 <= 4644945 * 11 ^ ButsonTowers.ShortIntervalBound.logStar (8*X : Nat) /\
    Packets (4*X) k /\
    forall m R r n e p h Y, Original X k m R r n e p h Y -> H (8*m)) atTop

namespace Original
variable {X k m R r n e p h start C : Nat} {Y : Real}
  (t : Original X k m R r n e p h Y)
include t

theorem scale (big : 1024 <= log X)
    (growth : 600 * log (log X) <= log X ^ (9/10 : Real)) :
    log X ^ 6 <= Y := by
  have l : 0 < log X := by linarith
  have b := (log_le_log (exp_pos _) t.scaleLow)
  rw [log_exp, <- t.root, log_pow] at b
  apply (log_le_log_iff (by positivity) t.pos).mp
  rw [log_pow]
  norm_num at b
  norm_num
  linarith

theorem block_size (big : 1024 <= log X) (lo : log X ^ 6 <= Y) :
    256 * log X <= (h : Real) /\ (h : Real)*log X^4 <= e /\ 10*h <= r := by
  have z : 1 <= log X := by linarith
  have p : 0 < log X := by linarith
  have lower : log X ^ 2 <= Y / log X ^ 4 := by
    field_simp
    ring_nf
    exact lo
  have upper := Nat.floor_le (show 0 <= Y / log X ^ 4 by have := t.pos; positivity)
  have next := Nat.lt_floor_add_one (Y / log X ^ 4)
  rw [<- t.block] at upper next
  field_simp at upper
  have ybig : 10 <= Y := by
    have aux : log X ^ 1 <= log X ^ 6 := by gcongr; decide
    rw [pow_one] at aux
    linarith
  refine And.intro (by nlinarith) (And.intro (upper.trans t.lowerE.le) ?_)
  have hy : (h : Real) <= Y := (le_mul_of_one_le_right (by positivity)
    (show (1 : Real) <= log X ^ 4 by simpa using (show log X ^ 0 <= log X ^ 4 by gcongr; decide))).trans upper
  have a : ((10*h : Nat) : Real) <= Y^100 := by
    push_cast
    calc
      _ <= Y * Y := by gcongr
      _ = Y^2 := (sq _).symm
      _ <= Y^100 := by gcongr <;> linarith
  rw [t.root] at a
  exact (Nat.cast_le.mp a).trans t.lowerR.le

theorem fits (big : 1024 <= Y) (small : (M k : Real) <= Y)
    (cc : ((1+5*C : Nat) : Real) <= Y) :
    (1+5*C)*(B k)^2*(D k*e)^14 * 2^k <= r := by
  have md := Primes.modulus_bounds k
  have d := (Nat.cast_le.mpr md.2.1).trans small
  have b := (Nat.cast_le.mpr md.2.2.1).trans small
  have a := (Nat.cast_le.mpr md.2.2.2.1).trans small
  have y : 1 <= Y := by linarith
  have de : ((D k*e : Nat) : Real) <= Y^3 := by
    rw [Nat.cast_mul]
    calc
      _ <= Y * (2*Y) := by gcongr; exact t.upperE
      _ <= Y * (Y*Y) := by gcongr; linarith
      _ = Y^3 := by ring
  refine le_trans ?_ t.lowerR.le
  refine Nat.cast_le.mp (show (((1+5*C)*(B k)^2*(D k*e)^14 * 2^k : Nat) : Real) <= R from ?_)
  rw [<- t.root, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  calc
    _ <= Y * Y^2 * (Y^3)^14 * Y := by gcongr
    _ = Y^46 := by ring
    _ <= Y^100 := by gcongr; decide

theorem toTest (big : 1024 <= log X) (lo : log X ^ 6 <= Y)
    (small : (M k : Real) <= log X) (ss : (start : Real) <= log X)
    (cc : ((1+5*C : Nat) : Real) <= log X) : Test (4*X) k start C m r n e p h := by
  have z : 1 <= log X := by linarith
  have yl : log X <= Y := by
    calc
      _ = log X ^ 1 := (pow_one _).symm
      _ <= log X ^ 6 := by gcongr; decide
      _ <= _ := lo
  have l := t.block_size big lo
  have hp : 0 < h := by exact_mod_cast (show (0 : Real) < h by linarith [l.1])
  have rp := t.primeR.pos
  have rx : r^2 <= X := by
    apply le_trans _ t.scaleHigh
    exact (Nat.pow_le_pow_left t.upperR _).trans (Nat.pow_le_pow_right
      (rp.trans_le t.upperR) (by decide))
  have rn : r <= n := Nat.le_of_mul_le_mul_left (by
    rw [<- sq, <- t.factor]
    exact rx.trans t.low) rp
  have nx : n <= 2*X := (Nat.le_mul_of_pos_left n rp).trans (t.factor.symm.le.trans t.high)
  have short : 100*h^2 <= X := by
    rw [show 100*h^2 = (10*h)^2 by ring]
    exact (Nat.pow_le_pow_left l.2.2 _).trans rx
  have room := Primes.room (k := k) hp short big l.2.1
  have startLe : start <= h := Nat.cast_le.mp (show (start : Real) <= h by linarith [l.1])
  have minLe : 256*M k <= h := by
    refine Nat.cast_le.mp (show ((256*M k : Nat) : Real) <= h from ?_)
    push_cast
    linarith [l.1]
  have re : 2 < e := by exact_mod_cast (show (2 : Real) < e by linarith [t.lowerE])
  have span := l.2.2
  exact Test.mk t.factor t.odd t.primeR (by omega) t.residue t.primeE re t.primeP
    t.lowerP t.upperP t.divisor hp (by omega) (by omega) (by omega)
    (by rw [(Primes.modulus_bounds k).2.2.2.2]; omega) room.1 room.2
    (t.fits (big.trans yl) (small.trans yl) (cc.trans yl))

end Original

theorem sectionEight_of_matrices {start C : Nat} (build : BuildMatrices start C) :
    SectionEight := by
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [t.eventually_ge_atTop 1024, t.eventually_ge_atTop (start : Real),
    t.eventually_ge_atTop ((1+5*C : Nat) : Real), packetGrowth 1 1 one_pos one_pos,
    t.eventually (PrimesReview.log_pow_le_rpow 1 600 (by norm_num : 0 < (9/10 : Real)))]
    with X big ss cc size growth
  obtain h := commonPackets (8*X)
  cases h with | intro k hk =>
  have pack : Packets (4*X) k := fun n hn nx => hk.2.2 n hn (by omega)
  refine Exists.intro k (And.intro hk.1 (And.intro hk.2.1 (And.intro pack ?_)))
  intro m R r n e p h Y a
  have small := size k hk.2.1
  rw [one_mul, rpow_one] at small
  change 1024 <= log X at big
  change 600 * log (log X)^1 <= log X ^ (9/10 : Real) at growth
  rw [pow_one] at growth
  have bound := small.trans ((log_le_sub_one_of_pos (by linarith : 0 < log X)).trans
    (by linarith : log X - 1 <= log X))
  exact (a.toTest big (a.scale big growth) bound ss cc).hadamard hk.1 pack build

end Young.Eight
