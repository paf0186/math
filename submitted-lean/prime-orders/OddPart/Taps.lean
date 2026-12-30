module
public import OddPart.Packets

/-! Rational taps as in the after-Young project, ButsonTowers/ShortIntervalPacket.
Only the column colours and the column Gram equations are needed. -/
@[expose] public section
namespace OddPart
open Matrix
variable {q b : Nat} [NeZero q]

abbrev Tap (b : Nat) := Matrix (Rows b) (Rows b) Rat

def readSign (v : Rat) : Int := if v = 1 then 1 else if v = -1 then -1 else 0

def Colours (T : Tap b) : Prop :=
  forall j c, Exists fun i : Fin b =>
    (T j (i,c) = 1 \/ T j (i,c) = -1) /\ forall k, k <> i -> T j (k,c) = 0

def forward (V : ZMod q -> Tap b) (t : ZMod q) : Tap b :=
  Finset.univ.sum fun x : ZMod q => if x.val < (x+t).val then
    (V x)^T * V (x+t) else 0

theorem column_of_taps (V : ZMod q -> Tap b) (j : Rows b)
    (col : forall x, Colours (V x)^T)
    (energy : (Finset.univ.sum fun x => (V x)^T * V x) = (2*(q:Rat)) .* (1 : Tap b))
    (lags : forall t, t <> 0 -> forward V t = 0) :
    Nonempty (Column b q) := by
  let f (x : ZMod q) (i : Rows b) := readSign (V x i j)
  have spec (x : ZMod q) (i : Rows b) : (f x i : Rat) = V x i j := by
    cases i with | mk k c =>
    cases col x j c with | intro l h =>
    change (readSign ((V x)^T j (k,c)) : Rat) = (V x)^T j (k,c)
    by_cases e : k = l
    . subst k
      rcases h.1 with s | s <;> rw [s] <;> norm_num [readSign]
    rw [h.2 k e]
    norm_num [readSign]
  have entry (x y : ZMod q) : (inner f x y : Rat) = ((V x)^T * V y) j j := by
    simp only [inner, Int.cast_sum, Int.cast_mul, spec, Matrix.mul_apply, transpose_apply]
  refine Nonempty.intro (Column.mk f ?_ (Correlation.mk ?_ ?_))
  . intro x c
    cases col x j c with | intro l h =>
    refine Exists.intro l (And.intro ?_ ?_)
    . change readSign ((V x)^T j (l,c)) = 1 \/ readSign ((V x)^T j (l,c)) = -1
      rcases h.1 with s | s <;> rw [s] <;> norm_num [readSign]
    . intro i ne
      change readSign ((V x)^T j (i,c)) = 0
      rw [h.2 _ ne]
      norm_num [readSign]
  . apply (show Function.Injective (fun z : Int => (z:Rat)) from Int.cast_injective)
    simp only [Int.cast_sum]
    simp_rw [entry]
    rw [<- Matrix.sum_apply, energy]
    simp
  . intro t ne
    apply (show Function.Injective (fun z : Int => (z:Rat)) from Int.cast_injective)
    have h := congrArg (fun M : Tap b => M j j) (lags t ne)
    simp only [forward, Matrix.sum_apply, Matrix.zero_apply] at h
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero, entry]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> rfl

end OddPart
