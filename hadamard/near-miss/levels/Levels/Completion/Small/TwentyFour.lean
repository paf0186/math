module

public import Levels.Completion.Small.Support.Last
public import Levels.Completion.Small.Support.Data

/-! Every pair at quarter-order six admits a completing transversal. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small
open Prefix

theorem all_twenty_four (p : Pair 6) : p.Admits := by
  have main : Done 6 stage6x0 := by
    apply step stage6x0_rows stage6x0_ok
    apply step stage6x1_rows stage6x1_ok
    apply step stage6x2_rows stage6x2_ok
    apply step stage6x3_rows stage6x3_ok
    apply step stage6x4_rows stage6x4_ok
    apply step stage6x5_rows stage6x5_ok
    apply step stage6x6_rows stage6x6_ok
    apply step stage6x7_rows stage6x7_ok
    apply step stage6x8_rows stage6x8_ok
    apply step stage6x9_rows stage6x9_ok
    apply step stage6x10_rows stage6x10_ok
    exact step stage6x11_rows stage6x11_ok last24
  exact start main p

end NearMiss.Levels.Completion.Small
