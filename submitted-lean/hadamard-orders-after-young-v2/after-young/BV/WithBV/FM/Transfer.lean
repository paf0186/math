/- Source: claude-review-base, Young/FM/Transfer.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Model3

/-! The transfer hypothesis: in every pattern sum of the fourth moment, the
prime weights `λ` may be replaced by the Cramér model `C_R` at
`R = (log X)^c0` with error `O(Y^7 / (log X)^13)`. This is the first step of
the proof of four-density.tex Lemma "forms" (Teravainen's Theorem 1.1 and the
generalized von Neumann inequality); the model count is proved here. -/

open Finset Filter Real

namespace Young.FM
open Young.Review

-- `TransferHyp` is defined in `Young.FM.PwDef`.

end Young.FM
