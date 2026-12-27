/- Source: claude-six-products and codex-young-two, Young/Two/WindowProof.lean. -/
import Young.Two.WindowSetup

/-! Recheck the two-product bound with the scale from one-window.tex. -/

namespace Young.Window

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
run_cmd Lean.Elab.Command.liftCoreM <| Replay.check [`Young.Filler.Setup.count_good_window,
  `Young.Filler.Setup.factor_lt]

end Young.Window
