import Eight.PrimeSupply
import Eight.PacketGrowth
import WithBV.Four.Recip

/- Young 2612.10047, Sections 8 and 11. The cofactor argument needs
only a fixed power of log X at the lower endpoint. -/
open Filter Finset Real

namespace Young.Eight

/-- Take primes in (exp(sqrt(log X)), sqrt X]. The double logarithms
of the endpoints differ by half of log log X minus log 2. -/
theorem reciprocalWindow : Filter.Eventually (fun X : Nat =>
    forall k : Nat, (M k : Real) <= log (log X) ->
      (M k : Real) <= log X / 2 /\
      Exists fun P : Finset Nat =>
        log (log X) / (48 * M k) <= recip P /\
        forall r : Nat, Membership.mem P r ->
          r.Prime /\ Dvd.dvd (M k) (r-1) /\ log X ^ 4000 <= r /\ r^2 <= X) atTop := by
  refine Review.Recip.recip_lower.elim fun Y lower => ?_
  have t := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ty := tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp t)
  filter_upwards [ty.eventually_ge_atTop Y, t.eventually_ge_atTop 4,
    (tendsto_log_atTop.comp t).eventually_ge_atTop 12,
    t.eventually (Review.Recip.polylog_le 1 (by norm_num : (0 : Real) < 4000)),
    eventually_gt_atTop 0] with X large h4 h12 hpoly hx
  intro k small
  let j := 7 + 72 * B k
  let L := log (log X)
  let y := exp (sqrt (log X))
  let z := sqrt X
  change 4 <= log X at h4
  change 12 <= L at h12
  change 4000 * L^1 <= sqrt (log X) at hpoly
  rw [pow_one] at hpoly
  have xp : (0 : Real) < X := by exact_mod_cast hx
  have lp : 0 < log X := by linarith
  have ly : log y = sqrt (log X) := log_exp _
  have lz : log z = log X / 2 := log_sqrt xp.le
  have yz : log y <= log z := by
    rw [ly, lz, sqrt_le_iff]
    exact And.intro (by positivity) (by nlinarith)
  have q : (M k : Real) = 2^j := by rw [modulus_pow]; push_cast; rfl
  have qy : (2 : Real)^j <= log y := by
    rw [<- q, ly]
    exact small.trans (by change L <= _; linarith)
  have yp : 0 < y := exp_pos _
  have zp : 0 < z := sqrt_pos.mpr xp
  have sw := lower y large z ((log_le_log_iff yp zp).mp yz) j (by unfold j; omega) qy
  let P := (Ioc (Nat.floor y) (Nat.floor z)).filter fun p =>
    p.Prime /\ Dvd.dvd (2^j) (p-1)
  refine And.intro (by rw [q, <- lz]; exact qy.trans yz)
    (Exists.intro P (And.intro ?mass ?bounds))
  case mass =>
    have gap : L / 4 <= log (log z) - log (log y) - 2 := by
      rw [lz, ly, log_div lp.ne' (by norm_num), log_sqrt lp.le]
      change L / 4 <= L - log 2 - L / 2 - 2
      linarith [log_two_lt_d9]
    rw [q]
    calc
      _ = (L / 4) / (12 * 2^j) := by unfold L; ring
      _ <= (log (log z) - log (log y) - 2) / (12 * 2^j) :=
        div_le_div_of_nonneg_right gap (by positivity)
      _ <= (log (log z) - log (log y) - 2) / (12 * 2^(j-1)) := by
        gcongr
        all_goals first | linarith | omega
      _ <= _ := sw
  case bounds =>
    intro r hr
    have m := mem_filter.mp hr
    have b := mem_Ioc.mp m.1
    have lo : log X ^ 4000 <= y := by
      apply (log_le_log_iff (by positivity) yp).mp
      rw [ly, log_pow]
      norm_num
      exact hpoly
    have hi : (r : Real) <= sqrt X := (Nat.cast_le.mpr b.2).trans (Nat.floor_le zp.le)
    refine And.intro m.2.1 (And.intro (by rw [modulus_pow]; exact m.2.2)
      (And.intro (lo.trans ((Nat.floor_lt yp.le).mp b.1).le) ?_))
    have h : (r : Real)^2 <= X := (le_sqrt (by positivity) xp.le).mp hi
    exact_mod_cast h

theorem primeSupply : PrimeSupply := by
  intro eta he
  have t := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [packetGrowth 1 1 one_pos one_pos,
    packetGrowth 3072 eta (by norm_num) he, reciprocalWindow,
    t.eventually (eventually_gt_atTop 0)] with X size rate window pos
  refine (commonPackets (8*X)).elim fun k hk => ?_
  have small := size k hk.2.1
  rw [one_mul, rpow_one] at small
  have primes := window k small
  refine primes.2.elim fun P hp => Exists.intro k (Exists.intro P
    (And.intro hk.1 (And.intro (fun n hn nx => hk.2.2 n hn (by omega))
      (And.intro primes.1 (And.intro ?_ hp.2)))))
  let L := log (log X)
  have mp : 0 < (M k : Real) := by rw [modulus_pow]; positivity
  change 0 < L at pos
  calc
    64 <= L / (48 * M k) * L ^ (-1 + eta) := by
      rw [show -1 + eta = eta - 1 by ring, rpow_sub_one pos.ne']
      have h : 3072 * (M k : Real) <= L ^ eta := rate k hk.2.1
      field_simp
      linarith
    _ <= _ := mul_le_mul_of_nonneg_right hp.1 (rpow_nonneg pos.le _)

end Young.Eight
