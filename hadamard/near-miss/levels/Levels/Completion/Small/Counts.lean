module

public import Levels.Completion.Small.Enumerate
@[expose] public section
namespace NearMiss.Levels.Completion.Small

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

theorem countsA : (enumerated 6 one 12).length = 36 := by decide +kernel
theorem countsB : (enumerated 6 (other 6 one) 12).length = 0 := by decide +kernel
theorem countsC : (enumerated 6 two 12).length = 0 := by decide +kernel
theorem countsD : (enumerated 6 three 12).length = 2 := by decide +kernel
theorem countsE : (enumerated 6 (other 6 three) 12).length = 32 := by decide +kernel
theorem countsF : (enumerated 6 four 12).length = 1 := by decide +kernel
theorem countsG : (enumerated 6 (other 6 four) 12).length = 10 := by decide +kernel

end NearMiss.Levels.Completion.Small
