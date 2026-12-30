import PrimeOrders.Closed

/- The character estimate before the passage from psi to theta. -/
open Filter Finset
namespace Young.PrimeOrders

theorem characterSix :
    Exists fun K : Real => And (0 < K)
      (Filter.Eventually (fun X : Nat =>
        forall (q : Nat) [NeZero q], Dyadic q -> q <= X ->
        forall (chi : DirichletCharacter Complex q) (h : Nat),
        1 <= h -> 100*h^2 <= X ->
        (starts X).sum (fun n =>
          Norm.norm (psi chi (n+h) - psi chi n - main chi h) ^ 2)
          <= K * X * h * Real.log X ^ 6) atTop) := by
  have g := dyadicG LFunction_ne_zero_of_half_lt_re
  have d := logDerivative g
  refine (perron g d).elim fun A a => (energy g d).elim fun C c => ?_
  have cp := c.1
  have wp := waveCost_pos
  refine Exists.intro (272 * waveCost * C + 40*A^2) (And.intro (by positivity) ?_)
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [a.2, c.2, eventually_ge_atTop 8, inf.eventually (eventually_ge_atTop 4)]
    with X err bound hX hL q inst dy qx chi h hp size
  have hx : h <= X := by nlinarith
  have u := bound q dy qx chi ((X : Real)/h) (by positivity)
  exact character_estimate hX hL dy chi hp hx (difference g) u.1 u.2 (err q dy qx chi)

end Young.PrimeOrders
