import PrimeOrders.Cofactors

open Filter Finset
namespace Young.PrimeOrders

/-- The uniform estimate needed from Young 2612.10047, Lemma 9.1. -/
def UniformReplacement : Prop :=
  Filter.Eventually (fun N : Nat => forall s : Stage, Sized N s ->
    Real.log N ^ 200 <= s.h ->
    (Icc N (2*N)).sum (fun n => (test s n - first s n)^2) <=
      N / Real.log N) atTop

theorem UniformReplacement.replacement (rep : UniformReplacement)
    {a : Nat -> Stage} (ad : Admissible a) : Replacement a := by
  intro e ep
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [rep, ad 200, inf.eventually (eventually_ge_atTop (1/e))]
    with N h u z
  apply (h (a N) u.1 u.2).trans
  change 1/e <= Real.log N at z
  have pos := lt_of_lt_of_le (by positivity : 0 < 1/e) z
  field_simp
  field_simp at z
  nlinarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg N : (0 : Real) <= N)]

end Young.PrimeOrders
