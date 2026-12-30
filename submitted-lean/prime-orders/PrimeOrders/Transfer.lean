import PrimeOrders.Character
import PrimeOrders.LogDerivative
import PrimeOrders.Energy
import PrimeOrders.Perron
import PrimeOrders.Difference
import PrimeOrders.Theta
import PrimeOrders.Cofactors

namespace Young.PrimeOrders

theorem character_of_g (g : G) : CharacterSI :=
  character_si (perron g (logDerivative g)) (energy g (logDerivative g)) (difference g)

theorem si_of_g (g : G) : SI :=
  si_of_characterSI (character_of_g g)

theorem from_g {a : Nat -> Stage} (young : YoungInput a) (rep : Replacement a)
    (g : G) : Conclusions :=
  from_si young rep (si_of_g g)

theorem from_nonvanishing {a : Nat -> Stage} (young : YoungInput a) (rep : Replacement a)
    (all : DirichletLNonvanishingRightOfHalf) : Conclusions :=
  from_g young rep (dyadicG all)

end Young.PrimeOrders
