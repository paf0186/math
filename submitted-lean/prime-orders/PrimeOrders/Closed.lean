import PrimeOrders.Transfer
import Main

/- The package theorem at cd181234705059a5719c24808d66945e79a23cab
   has type DirichletLNonvanishingRightOfHalf, including all levels. -/
namespace Young.PrimeOrders

theorem package_si : SI :=
  si_of_g (dyadicG LFunction_ne_zero_of_half_lt_re)

theorem from_young {a : Nat -> Stage} (young : YoungInput a) (rep : Replacement a) :
    Conclusions :=
  from_nonvanishing young rep LFunction_ne_zero_of_half_lt_re

end Young.PrimeOrders
