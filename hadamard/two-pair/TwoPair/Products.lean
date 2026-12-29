module

public import TwoPair.RecursiveInputs
public import TwoPair.Rotation
public import TwoPair.Five

/-!
# Combining the two kinds of input multiplication

The two common-cut factors need not be cyclic or relatively prime.
The middle factor may itself have been obtained by iterating a flat multiplier.
-/

@[expose] public section

namespace TwoPair.Sparse

variable {G H K : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
  [Fintype G] [Fintype H] [Fintype K]
  {u : Fin 4 → G → ℤ} {v : Fin 4 → H → ℤ} {w : Fin 4 → K → ℤ}
  {h : G} {k : K}

/-- Two independent common cuts and one split input. -/
theorem three_factors [DecidableEq H] (hu : Hyp h u) (cu : CommonCut u) (hv : Split v)
    (hw : Hyp k w) (cw : CommonCut w) :
    HasHadamard (4 * (Fintype.card G * Fintype.card H * Fintype.card K)) := by
  simpa only [Fintype.card_prod] using product_order (extend_paired hu cu hv) hw cw

theorem Supply.two_cuts {n : ℕ} (s : Supply n) (hu : Hyp h u) (cu : CommonCut u)
    (hw : Hyp k w) (cw : CommonCut w) :
    HasHadamard (4 * (Fintype.card G * n * Fintype.card K)) := by
  obtain ⟨_,_,_,_,_,hv,_,rfl⟩ := s
  exact three_factors hu cu hv hw cw

/-- One unbounded multiplication followed by two freely chosen base inputs. -/
theorem tower_two_cuts (j : ℕ) (hu : Hyp h u) (cu : CommonCut u)
    (hw : Hyp k w) (cw : CommonCut w) :
    HasHadamard (4 * (Fintype.card G * (9^j*5) * Fintype.card K)) :=
  (tower j).two_cuts hu cu hw cw

/-- Unconditional example. All three parameters are independent. -/
theorem tower_two_powers (j a b : ℕ) :
    HasHadamard (4 * ((2^a+1) * (9^j*5) * (2^b+1))) := by
  obtain ⟨_,_,hu,cu⟩ := power_input a
  obtain ⟨_,_,hw,cw⟩ := power_input b
  simpa only [ZMod.card] using tower_two_cuts j hu cu hw cw

end TwoPair.Sparse
