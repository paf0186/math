import PrimeOrders.Fixed
import PrimeOrders.Closed
import PrimeOrders.Valuation

namespace Young.PrimeOrders

/-- The analytic input is discharged by the GRH package in PrimeOrders.Closed.
    The remaining two propositions are the shared finite construction and
    the uniform estimate of Young 2612.10047, Lemma 9.1. -/
theorem prime_orders_of_inputs (rows : Eight.RowConstruction) (rep : UniformReplacement) :
    Conclusions :=
  fixed_si rows rep package_si

end Young.PrimeOrders
