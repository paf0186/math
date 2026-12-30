import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block

namespace ButsonTowers.ShortIntervalPacket
open scoped Kronecker
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {n : ℕ}

/-- The middle window runs forward at upper right and backwards at lower left.
The exterior windows occupy the two diagonal blocks. -/
def insertionTap (E : Fin n → Matrix ι ι ℚ) (W : Fin n → Matrix κ κ ℚ) (v : Fin n) :
    Matrix ((ι×κ) ⊕ (ι×κ)) ((ι×κ) ⊕ (ι×κ)) ℚ :=
  Matrix.fromBlocks (E v ⊗ₖ 1) (1 ⊗ₖ W v) (-(1 ⊗ₖ (W v.rev).transpose)) ((E v.rev).transpose ⊗ₖ 1)

end ButsonTowers.ShortIntervalPacket
