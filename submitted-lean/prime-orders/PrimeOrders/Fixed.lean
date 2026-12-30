import PrimeOrders.Transfer
import Eight.FromRows
import Eight.PacketGrowth
import Eight.PrimeWitness

/- The finite inputs of the shared construction allow the cofactor test
   at h = ceil(log(N)^200), Y = h log(N)^4. -/
open Filter Finset
open scoped Classical
namespace Young.PrimeOrders
open Young.Eight

theorem small_packets : Filter.Eventually (fun N : Nat =>
    Exists fun k => 2 <= k /\ Packets (4*N) k /\ (Eight.M k : Real) <= Real.log N) atTop := by
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [packetGrowth 1 1 (by norm_num) (by norm_num),
    inf.eventually (eventually_ge_atTop 1)] with N lim big
  refine (commonPackets (8*N)).elim fun k hk => ?_
  have upper := lim k hk.2.1
  rw [one_mul, Real.rpow_one] at upper
  refine Exists.intro k (And.intro hk.1 (And.intro ?_ ?_))
  . exact fun n hn nx => hk.2.2 n hn (by omega)
  . change 1 <= Real.log N at big
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log N)]

theorem width_budget : Filter.Eventually (fun N : Nat =>
    Real.log N ^ 4000 <= 25 * Real.exp (Real.log N ^ (9/10 : Real)) ^ 2) atTop := by
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [inf.eventually (PrimesReview.log_pow_le_rpow 1 4000
    (by norm_num : (0 : Real) < 9/10)), inf.eventually (eventually_ge_atTop 1)]
    with N h b
  change 1 <= Real.log N at b
  change 4000 * Real.log (Real.log N) ^ 1 <= Real.log N ^ (9/10 : Real) at h
  rw [pow_one] at h
  have z : 0 < Real.log N := by linarith
  have exp1 : 1 <= Real.exp (Real.log N ^ (9/10 : Real)) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have p : Real.log N ^ 4000 <= Real.exp (Real.log N ^ (9/10 : Real)) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    exact_mod_cast h
  nlinarith

theorem width_of_pass {N k start C n : Nat}
    (build : BuildMatrices start C) (hk : 2 <= k) (P : Packets (4*N) k)
    (big : 1024 <= Real.log N) (ss : (start : Real) <= Real.log N)
    (cc : ((1+5*C : Nat) : Real) <= Real.log N) (sz : Sized N (Primes.scale N k))
    (cap : Real.log N ^ 4000 <= 25 * Real.exp (Real.log N ^ (9/10 : Real)) ^ 2)
    (hn : Membership.mem (Icc N (2*N)) n) (odd : Odd n) (ok : pass (Primes.scale N k) n) :
    Width N n := by
  refine (Primes.dimensions big ss cc sz hn odd ok).elim fun e he =>
    he.elim fun u hu => hu.elim fun Q hQ => ?_
  refine (hQ.1.otherWidth hk P build).elim fun d hd =>
    Exists.intro d (And.intro hd.1 (And.intro hd.2.2 ?_))
  apply le_trans _ (hQ.2.trans cap)
  apply Nat.cast_le.mpr
  exact hd.2.1.trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem fixed_rare (rows : RowConstruction) (rep : UniformReplacement) (si : SI) :
    Rare := by
  refine (assembly squareFactors rows).elim fun start h =>
    h.elim fun C build => ?_
  refine (Primes.cofactor_count rep si).elim fun A a => ?_
  intro e ep
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [small_packets, width_budget, a.2,
    inf.eventually (eventually_ge_atTop 1024), inf.eventually (eventually_ge_atTop (start : Real)),
    inf.eventually (eventually_ge_atTop ((1+5*C : Nat) : Real)),
    inf.eventually (eventually_ge_atTop (A/e)),
    tendsto_natCast_atTop_atTop.eventually (Primes.small_logs 3000)]
    with N pk cap bound big ss cc rate poly
  change 1024 <= Real.log N at big
  change A/e <= Real.log N at rate
  refine pk.elim fun k hk => ?_
  have sz := Primes.scale_size big poly hk.2.2
  have b := bound _ sz (Primes.scale_long N k)
  have sub : (exceptional N).card <= (Primes.misses N (Primes.scale N k)).card := by
    apply card_le_card
    intro n hn
    have m := mem_filter.mp hn
    exact mem_filter.mpr (And.intro m.1 (fun ok => m.2.2
      (width_of_pass build hk.1 hk.2.1 big ss cc sz cap m.1 m.2.1 ok)))
  apply le_trans (Nat.cast_le.mpr sub)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log N)
  apply b.trans
  field_simp at rate
  linarith [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg N : (0 : Real) <= N)]

theorem fixed_si (rows : RowConstruction) (rep : UniformReplacement) (si : SI) :
    Conclusions :=
  conclusions (count (fixed_rare rows rep si))

theorem fixed_g (rows : RowConstruction) (rep : UniformReplacement) (g : G) :
    Conclusions :=
  fixed_si rows rep (si_of_g g)

end Young.PrimeOrders
