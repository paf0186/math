module

public import Levels.Completion.Counterexample.Matrices
public import Levels.Completion.Bessel

/-! An order thirty-two matching square with a partial extension of size eight. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Counterexample
open Matrix Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem complement : forall i, Signs (join (V i) (U i)) := by
  unfold Signs Sign
  decide +kernel

theorem gramU : Gram U 7 := gram_dot.mpr (by decide +kernel)
theorem gramV : Gram V 9 := gram_dot.mpr (by decide +kernel)

def pair : Pair 8 where
  order := by decide
  U := U
  V := V
  signs := complement
  low := gramU
  high := gramV

noncomputable def X : Mat 32 := pair.square (standard 8) (standard 8)

def choice : Mask 8 := fun i => (464:Nat).testBit i.val

def words : Array Nat := #[0x0afa259f,0x3a0376ee,0x5ba00c72,0x63d31144,
  0x6c08595f,0xb65a4471,0xbf751dcb,0xc0471cb7]

def extraRows (t : Fin 8) : Word 8 := fun j =>
  if (words[t.val]!).testBit (Sum.elim Fin.val (fun i => 16+i.val) j) then -1 else 1

theorem added (i : Fin 8) : (pair.pick choice).Addition (extraRows i) := by
  constructor
  . intro j
    unfold extraRows
    split
    . exact Or.inr rfl
    exact Or.inl rfl
  revert i
  decide +kernel

theorem eight_more : Extra X 8 := by
  apply (pair.extra_iff (standard 8) (standard 8)).mpr
  refine Exists.intro choice (Exists.intro extraRows (And.intro added ?_))
  decide +kernel

end NearMiss.Levels.Completion.Counterexample
