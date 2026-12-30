import Eight.Construction
import Eight.RowsAssembly
import Eight.Differences
import Eight.Cycle
import Eight.Initial
import Eight.Stars

/- Young 2612.10047, Sections 4.4 through 7. -/
namespace Young.Eight

theorem finishRowsBound : FinishRows 10 (Rows.rowCost 34) :=
  Rows.finishAt Rows.initial Rows.stars Rows.differencesAt Rows.cycle

theorem finishRows : Exists fun start => Exists fun C => FinishRows start C :=
  Exists.intro 10 (Exists.intro (Rows.rowCost 34) finishRowsBound)

end Young.Eight
