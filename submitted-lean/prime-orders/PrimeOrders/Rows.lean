import PrimeOrders.FixedClosed
import Eight.Young91

/- Replacement is proved in Eight.Young91. The analytic input is
   explicit in the first three results. The last two use the package
   proof of dyadic nonvanishing via PrimeOrders.Closed. -/
namespace Young.PrimeOrders

theorem grid_of_width {a : Nat -> Stage} (young : YoungInput a) (s : OnGrid a) :
    Conclusions :=
  from_grid young (uniformReplacement.replacement young.1) s

theorem rows_si (rows : Eight.RowConstruction) (si : SI) : Conclusions :=
  fixed_si rows uniformReplacement si

theorem rows_g (rows : Eight.RowConstruction) (g : G) : Conclusions :=
  fixed_g rows uniformReplacement g

theorem from_width {a : Nat -> Stage} (young : YoungInput a) : Conclusions :=
  from_young young (uniformReplacement.replacement young.1)

theorem from_rows (rows : Eight.RowConstruction) : Conclusions :=
  prime_orders_of_inputs rows uniformReplacement

end Young.PrimeOrders
