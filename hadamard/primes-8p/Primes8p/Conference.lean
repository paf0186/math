import Primes8p.Fill
import Young.ConferenceBlocks

open Matrix
noncomputable section
namespace Young.Primes8p

local infixr:73 " .* " => HSMul.hSMul
local postfix:1024 "^T" => Matrix.transpose

variable {k p : Nat}
abbrev Point (k : Nat) := Prod (Fin k) Bool
abbrev Line (k : Nat) := Sum (Point k) Bool
abbrev Orbit (k : Nat) := Option (Fin k)

def spot : Equiv (Prod (Orbit k) Bool) (Line k) where
  toFun
    | (some i, b) => .inl (i,b)
    | (none, b) => .inr b
  invFun
    | .inl (i,b) => (some i,b)
    | .inr b => (none,b)
  left_inv := by
    intro a
    cases a with | mk i b => cases i <;> rfl
  right_inv := by
    intro a
    cases a with
    | inl x => cases x; rfl
    | inr b => rfl

private def halves {I : Type} : Equiv (Prod I Bool) (Sum I I) where
  toFun
    | (i,false) => .inl i
    | (i,true) => .inr i
  invFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  left_inv := by
    intro a
    cases a with | mk i b => cases b <;> rfl
  right_inv := by intro a; cases a <;> rfl

/-- Young 2612.10047v1, Section 4.4, with one orbit reserved for the extras. -/
structure PairedConference (k p : Nat) extends Conference (Line k) p where
  across : forall i j : Orbit k, Ne i j ->
    mat (spot (i,false)) (spot (j,false)) * mat (spot (i,false)) (spot (j,true)) *
    mat (spot (i,true)) (spot (j,false)) * mat (spot (i,true)) (spot (j,true)) = -1
  within : forall i : Orbit k,
    mat (spot (i,false)) (spot (i,true)) = mat (spot (i,true)) (spot (i,false))

private theorem blocksGram {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I Real} {q : Real} (h : ConferenceBlocks q A B) :
    fromBlocks A B B (-A) * (fromBlocks A B B (-A))^T = q .* (1 : Matrix (Sum I I) (Sum I I) Real) := by
  rw [fromBlocks_transpose, fromBlocks_multiply, <- fromBlocks_one, fromBlocks_smul]
  simp [h.symmA, h.symmB, h.comm, h.energy, add_comm (B*B) (A*A)]

private theorem blocksToPairs {A B : Matrix (Fin (k+1)) (Fin (k+1)) Real}
    (h : ConferenceBlocks (p : Real) A B) : Nonempty (PairedConference k p) := by
  let e : Equiv (Orbit k) (Fin (k+1)) := Fintype.equivFinOfCardEq (by simp [Orbit])
  let f : Equiv (Line k) (Sum (Fin (k+1)) (Fin (k+1))) :=
    spot.symm.trans (halves.trans (Equiv.sumCongr e e))
  let C := (fromBlocks A B B (-A)).submatrix f f
  have gram : C * C^T = (p : Real) .* (1 : Matrix (Line k) (Line k) Real) := by
    unfold C
    rw [transpose_submatrix, submatrix_mul_equiv, blocksGram h, submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]
  have off (i j : Line k) (ne : Ne i j) : Membership.mem (unitary Real) (C i j) := by
    have nij := f.injective.ne ne
    change Membership.mem (unitary Real) (fromBlocks A B B (-A) (f i) (f j))
    generalize f i = x, f j = y at *
    cases x with
    | inl a =>
      cases y with
      | inl b => exact h.off a b (fun he => nij (congrArg Sum.inl he))
      | inr b => exact h.full a b
    | inr a =>
      cases y with
      | inl b => exact h.full a b
      | inr b =>
        have m := h.off a b (fun he => nij (congrArg Sum.inr he))
        change Membership.mem (unitary Real) (-(A a b))
        constructor <;> simpa using m.1
  let c : Conference (Line k) p :=
    { mat := C
      diag := by
        intro i
        change fromBlocks A B B (-A) (f i) (f i) = 0
        cases f i <;> simp [h.diag]
      sign := off
      gram := by
        intro i j
        simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
          congrArg (fun D : Matrix (Line k) (Line k) Real => D i j) gram }
  refine Nonempty.intro { toConference := c, across := ?_, within := ?_ }
  . intro i j ne
    have s := square (h.off _ _ (e.injective.ne ne))
    have t := square (h.full (e i) (e j))
    simp [c, C, f, halves]
    calc
      _ = (A (e i) (e j) * A (e i) (e j) * (B (e i) (e j) * B (e i) (e j))) := by ring
      _ = 1 := by rw [s, t, one_mul]
  . intro i
    simp [c, C, f, halves]

theorem pairedConference (hp : p.Prime) (res : p % 4 = 1) (size : p = 2*k+1) :
    Nonempty (PairedConference k p) := by
  have odd : Odd (k+1) := by
    refine Exists.intro (k/2) ?_
    omega
  have eq : 2*(k+1)-1 = p := by omega
  refine (conferenceBlocks odd (by rwa [eq])).elim fun A ha => ha.elim fun B h => ?_
  rw [eq] at h
  exact blocksToPairs h

end Young.Primes8p
