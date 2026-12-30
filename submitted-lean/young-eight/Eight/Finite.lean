import Eight.FromRows
import Eight.FinishRows

/- Young 2612.10047, Theorem 2.1 and Section 8. -/
namespace Young.Eight

theorem buildMatrices : Exists fun start => Exists fun C => BuildMatrices start C :=
  assembly squareFactors finishRows

theorem otherWidth : Exists fun start => Exists fun C =>
    forall {x k n e u Q : Nat}, 2 <= k -> Packets x k ->
      Dimensions x k start n e u Q -> OtherWidth n (B k) (D k*e) C := by
  cases buildMatrices with | intro start h =>
  cases h with | intro C build =>
  exact Exists.intro start (Exists.intro C
    (fun hk packets dim => dim.otherWidth hk packets build))

theorem ordersOfTest : ArithmeticOrders :=
  finite_of_rows finishRows

end Young.Eight
