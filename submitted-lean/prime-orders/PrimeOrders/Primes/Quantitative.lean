import PrimeOrders.Primes.Consequences
import PrimeOrders.Primes.Lower
import PrimeOrders.Primes.Cofactor
import PrimeOrders.Primes.Matrix
import PrimeOrders.Primes.FullSI
import PrimeOrders.Primes.Disk
import PrimeOrders.Primes.Mellin
import PrimeOrders.Primes.Poles
import PrimeOrders.Primes.Smooth

/- The analytic assumptions in the primes paper are separate.
   In particular the first row uses only the original grid. -/
namespace Young.PrimeOrders.Primes

theorem paper_si_of_g (g : G) : PaperSI :=
  Exists.intro 6 (full_to_grid (full_si g) .original)

theorem cofactor_si (s : PaperSI) : BadCofactors .original :=
  s.elim fun _ est => bad_cofactors (Or.inl rfl) est grid_of_integral few_cofactors

theorem misses_of_cost {d : Mode} (orig : BadCofactors .original) (cost : BadCofactors d) :
    Misses d :=
  Filter.Eventually.of_forall fun b =>
    matching sum_blocks (tests_upper orig cost b) (tests_lower d b)

theorem misses_si (s : PaperSI) : Misses .original :=
  misses_of_cost (cofactor_si s) (cofactor_si s)

theorem orders_paper_si (s : PaperSI) : Conclusions :=
  conclusions_of_misses matrix_width (misses_si s)

theorem failures_si (s : PaperSI) : GlobalUpper fails (rate .original) :=
  actual_failures matrix_width (misses_si s)

theorem misses_g (g : G) : Misses .extended :=
  misses_of_cost (cofactor_si (paper_si_of_g g)) (bad_cofactors (Or.inr rfl)
    (full_to_grid (full_si g) .extended) grid_of_integral few_cofactors)

theorem failures_g (g : G) : GlobalUpper fails (rate .extended) :=
  actual_failures matrix_width (misses_g g)

theorem smooth_of_g (g : G) : SmoothCount :=
  smooth_count (mellin_shift g) (pole_integral (local_poles g))

theorem uniform_g (g : G) : Uniform :=
  uniform_of_sample (misses_g g) (sample_lower (smooth_of_g g))

end Young.PrimeOrders.Primes
