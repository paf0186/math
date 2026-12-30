import WithBV.Four.FourFinal
import WithBV.Four.Four52
import Young.Three.Top

/-! 2612.09452, Appendix A, item C, row 5. -/

open Filter
namespace Young.Review

theorem four_doublings_52_final (rep : Replace) (cm : ClassMass) (fl : FourLarge) :
    Exists fun d : Real => And (0 < d)
      (Filter.Eventually (fun x : Nat => d * x <= (Young.Results.oddOrders16 x).card) atTop) :=
  four_doublings_52 Young.threeLogSmooth rep cm fl youngLemma52

end Young.Review
