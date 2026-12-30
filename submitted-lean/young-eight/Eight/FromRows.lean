import Eight.SquareFactors
import Eight.Threshold

/- Young 2612.10047, Theorem 2.1 and Section 8. -/
namespace Young.Eight

theorem finite_of_rows (rows : RowConstruction) : ArithmeticOrders :=
  arithmeticOrders squareFactors rows

theorem rate_of_rows (rows : RowConstruction) (count : forall s C, PrimeTests s C) :
    AlmostAllEightRate :=
  rate_of_inputs squareFactors rows count

end Young.Eight
