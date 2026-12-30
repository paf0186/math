import Eight.PrimePairs
import Eight.PrimeVariance

/- Count the exceptional odd m of Young 2612.10047, Section 11. -/
namespace Young.Eight.Primes
open Filter Finset PrimeOrders
open scoped Classical

theorem log_saving {A eta : Real} (ap : 0 < A) (ep : 0 < eta) :
    Filter.Eventually (fun X : Nat => 16*A <=
      Real.log X * Real.log (Real.log X) ^ (-1+eta)) atTop := by
  have t := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  have u := Real.tendsto_log_atTop.comp t
  filter_upwards [u.eventually_ge_atTop 1, u.eventually_ge_atTop (16*A),
    t.eventually (small_logs 2)] with X h1 h2 h3
  let L := Real.log (Real.log X)
  change 1 <= L at h1
  change 16*A <= L at h2
  change L^2 <= Real.log X at h3
  have lp : 0 < L := by linarith
  have p : 1 <= L^(-1+eta) * L := by
    rw [<- Real.rpow_add_one lp.ne', show -1+eta+1 = eta by ring]
    exact Real.one_le_rpow h1 ep.le
  calc
    _ <= 16*A * (L^(-1+eta) * L) := le_mul_of_one_le_right (by positivity) p
    _ = (16*A * L) * L^(-1+eta) := by ring
    _ <= Real.log X * L^(-1+eta) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg lp.le _)
      rw [sq] at h3
      exact (mul_le_mul_of_nonneg_right h2 lp.le).trans h3

theorem odd_count (supply : PrimeSupply) (rep : UniformReplacement)
    (si : SI) (start C : Nat) : OddTests start C := by
  intro eta ep
  refine (cofactor_count rep si).elim fun A c => ?_
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  have ready := c.2.and (tendsto_natCast_atTop_atTop.eventually (small_logs 3000))
  refine (eventually_atTop.mp ready).elim fun N0 good => ?_
  filter_upwards [supply eta ep, log_saving c.1 ep, eventually_ge_atTop (N0^2),
    eventually_ge_atTop 1, inf.eventually_ge_atTop 2048,
    inf.eventually_ge_atTop (2 * (start : Real)),
    inf.eventually_ge_atTop (2 * ((1+5*C : Nat) : Real)),
    (Real.tendsto_log_atTop.comp inf).eventually_ge_atTop 1]
      with X sp save x0 x1 big s0 c0 lp
  refine sp.elim fun k hk => hk.elim fun P hp => ?_
  have primes := hp.2.2.2.2
  change 2048 <= Real.log X at big
  change 2 * (start : Real) <= Real.log X at s0
  change 2 * ((1+5*C : Nat) : Real) <= Real.log X at c0
  change 1 <= Real.log (Real.log X) at lp
  have pr : forall p : Nat, Membership.mem P p -> p.Prime := fun p h => (primes p h).1
  have sub : LE.le (oddBlock start C X) (Icc 1 (2*X)) := by
    intro m hm
    have b := mem_Icc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr (And.intro (x1.trans b.1) b.2)
  have size : P.card <= X := by
    have small : LE.le P (Icc 1 X) := by
      intro p h
      exact mem_Icc.mpr (And.intro (pr p h).one_le
        (by nlinarith only [(primes p h).2.2.2, (pr p h).pos]))
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card small
  refine rare sub pr size (Real.rpow_pos_of_pos (by linarith only [lp]) _) hp.2.2.2.1 ?_
  intro r hr
  have a := primes r hr
  have rp := a.1.pos
  have rx := a.2.2.2
  have nx := endpoints rp rx
  have log := (logs rp rx).1
  have n0 : N0 <= lower X r := by nlinarith only [x0, nx.2.2.2]
  have t := good _ n0
  have large : 1024 <= Real.log (lower X r) := by linarith only [log, big]
  have small := hp.2.2.1.trans log
  have sz := scale_size large t.2 small
  have ss : (start : Real) <= Real.log (lower X r) := by linarith only [log, s0]
  have cc : ((1+5*C : Nat) : Real) <= Real.log (lower X r) := by linarith only [log, c0]
  have few := t.1 _ sz (scale_long _ _)
  have inj := injection large ss cc sz hp.1 hp.2.1 a.1 rx a.2.1 a.2.2.1
  exact (Nat.cast_le.mpr inj).trans (convert_rate rp nx.2.1 log
    (by linarith only [big]) c.1 save few)

end Young.Eight.Primes
