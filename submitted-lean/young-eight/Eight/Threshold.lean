import Eight.Reduction

/- Young 2612.10047, Theorems 2.1 and 1.1. The start of the
construction is uniform in the packet cutoff and all arithmetic data. -/
namespace Young.Eight
open Filter ButsonTowers.ShortIntervalBound

theorem Dimensions.lower {x k s t n e u Q : Nat} (h : Dimensions x k t n e u Q)
    (le : s <= t) : Dimensions x k s n e u Q :=
  { h with enough := le.trans h.enough }

theorem FinishRows.raise {s t C : Nat} (h : FinishRows s C) (le : s <= t) :
    FinishRows t C := by
  intro x k n e u Q w hk P dim first sq order odd A B conf
  exact h hk P (dim.lower le) first sq order odd conf

def RowConstruction : Prop := Exists fun start => Exists fun C => FinishRows start C

theorem assembly (square : SquareFactors) (rows : RowConstruction) :
    Exists fun start => Exists fun C => BuildMatrices start C := by
  cases rows with | intro s rows =>
  cases rows with | intro C rows =>
  cases eventually_atTop.1 enoughForSquares with | intro t large =>
  exact Exists.intro (max s t) (Exists.intro C
    (build_of_rows square (fun u hu => large u (le_trans (le_max_right _ _) hu))
      (rows.raise (le_max_left _ _))))

/-- Young 2612.10047, Section 8, with the scale margins in Test. -/
def ArithmeticOrders : Prop :=
  Exists fun start => Exists fun C => forall x : Nat, Exists fun k : Nat =>
    2 <= k /\ k+1 <= 4644945 * 11 ^ logStar (x : Real) /\
    forall m r n e p h : Nat, Test x k start C m r n e p h -> H (8*m)

theorem arithmeticOrders (square : SquareFactors) (rows : RowConstruction) :
    ArithmeticOrders := by
  cases assembly square rows with | intro s build =>
  cases build with | intro C build =>
  refine Exists.intro s (Exists.intro C ?_)
  intro x
  cases commonPackets x with | intro k data =>
  exact Exists.intro k (And.intro data.1 (And.intro data.2.1
    (fun _ _ _ _ _ _ test => test.hadamard data.1 data.2.2 build)))

theorem rate_of_inputs (square : SquareFactors) (rows : RowConstruction)
    (count : forall s C, PrimeTests s C) : AlmostAllEightRate := by
  cases assembly square rows with | intro s build =>
  cases build with | intro C build =>
  exact rate_of_tests build (count s C)

theorem almostAll_of_inputs (square : SquareFactors) (rows : RowConstruction)
    (count : forall s C, PrimeTests s C) : AlmostAllEight :=
  (rate_of_inputs square rows count).almostAll

end Young.Eight
