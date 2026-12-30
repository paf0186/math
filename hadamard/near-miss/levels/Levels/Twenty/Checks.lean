module

public import Levels.Twenty.Profiles

/-! Exhaust the remaining multisets of row statistics. -/
public section
namespace NearMiss.Levels.Twenty

set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

theorem odd_large : possible 0 16 = false := by decide +kernel
theorem seven : possible 1 7 = false := by decide +kernel
theorem eight : possible 1 8 = false := by decide +kernel
theorem six : possible 2 6 = false := by decide +kernel
theorem four : possible 3 4 = false := by decide +kernel
theorem two : possible 4 2 = false := by decide +kernel
theorem one : possible 4 1 = false := by decide +kernel
theorem none : possible 4 0 = false := by decide +kernel

end NearMiss.Levels.Twenty
