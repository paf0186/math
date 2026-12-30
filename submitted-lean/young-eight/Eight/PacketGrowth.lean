import Eight.Arithmetic
import Young.A11
import WithBV.PrimesAsymp
import WithBV.Review.Almost.Top

/- Young 2612.10047, Sections 2.1 and 11. -/
open Filter Real ButsonTowers.ShortIntervalBound

namespace Young.Eight

theorem modulus_pow (k : Nat) : M k = 2^(7 + 72*B k) := by
  unfold M D G g
  rw [show (16 : Nat) = 2^4 by decide, <- pow_mul, show (64 : Nat) = 2^6 by decide,
    <- pow_succ', <- pow_add, <- pow_add, <- pow_add]
  congr 1
  ring

/-- A fourth binary logarithm in the bound on B leaves three after
exponentiation. The packet cutoff 8X allows use of the port's scale. -/
theorem packetExp : Filter.Eventually (fun X : Nat =>
    forall k : Nat, k+1 <= 4644945 * 11 ^ logStar (8*X : Nat) ->
      (2 : Real)^(B k) <= 4 * log (log (log X))) atTop := by
  have t : Tendsto (fun X : Nat => ((8*X : Nat) : Real)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun X => show X <= 8*X by omega) tendsto_id)
  have tb := tendsto_logb_atTop (by norm_num : (1 : Real) < 2)
  have tl := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (A11.gap11 4644945 1 4), _root_.Review.Almost.ev_logb_logb,
    (tb.comp (tb.comp t)).eventually (eventually_gt_atTop 1), tl.eventually_ge_atTop 2]
    with X hgap htop hpos hL
  intro k hk
  let v := logb 2 (logb 2 (8*X : Nat))
  let L := log (log X)
  change 1 < v at hpos
  change 2 <= L at hL
  have expBound : (B k : Real) <= logb 2 (logb 2 v) := by
    rw [pow_one] at hgap
    refine le_trans ?_ hgap
    unfold B
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
  rw [le_logb_iff_rpow_le (by norm_num) (logb_pos (by norm_num) hpos),
    rpow_natCast] at expBound
  have lp : 0 < L := by linarith
  have l2 := log_two_gt_d9
  have lL : log 2 <= log L := log_le_log (by norm_num) hL
  calc
    _ <= logb 2 v := expBound
    _ <= logb 2 (2*L) := logb_le_logb_of_le (by norm_num) (by linarith) htop
    _ <= 4 * log L := by
      rw [logb, log_mul (by norm_num) lp.ne']
      have : 0 < log 2 := by linarith
      field_simp
      nlinarith

/-- The modulus is smaller than every fixed positive power of log log X,
even after multiplying by a fixed positive constant. -/
theorem packetGrowth (c eta : Real) (hc : 0 < c) (he : 0 < eta) :
    Filter.Eventually (fun X : Nat =>
      forall k : Nat, k+1 <= 4644945 * 11 ^ logStar (8*X : Nat) ->
        c * M k <= log (log X) ^ eta) atTop := by
  have tl := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [packetExp, tl.eventually
    (PrimesReview.log_pow_le_rpow 72 (c * 2^7 * 4^72) he)] with X bound small
  intro k hk
  rw [modulus_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm 72, pow_mul]
  calc
    _ <= c * (2^7 * (4 * log (log (log X)))^72) := by
      gcongr
      exact bound k hk
    _ = c * 2^7 * 4^72 * log (log (log X))^72 := by rw [mul_pow]; ring
    _ <= _ := small

end Young.Eight
