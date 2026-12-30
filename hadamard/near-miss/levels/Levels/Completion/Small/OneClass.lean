module

public import Levels.Completion.Small.Orbit
public import Levels.Completion.Small.Short
import Mathlib.Tactic

/-! Certificates that the normalized signings all represent one square
at each of the first three orders. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Orbit
open Prefix

variable {q n : Nat} {X : Mat n} {p y : Pair q}

def entry (m : Nat) (i : Idx q) : Idx q :=
  if h : idx m i.val < 2*q then Fin.mk _ h else i

def sgn (m : Nat) (i : Idx q) : Int := if m.testBit i.val then -1 else 1

theorem signs (m : Nat) : Signs (sgn (q := q) m) := by
  intro i
  simp only [sgn]
  split <;> unfold Sign <;> omega

def test (x z : Input) (q r ri c ci u v w t : Nat) : Bool :=
  bij (2*q) r ri && bij (2*q) c ci &&
    (List.finRange (2*q)).all fun i => (List.finRange (2*q)).all fun j =>
      (decode q z.u i j == sgn u i * (sgn v j * decode q x.u (entry r i) (entry c j))) &&
      (decode q z.v i j == sgn w i * (sgn t j * decode q x.v (entry r i) (entry c j)))

theorem equivalent {x z : Input} {a : Valid q x} {b : Valid q z}
    (r ri c ci u v w t : Nat) (h : test x z q r ri c ci u v w t = true) (hx : Form X (pair x a)) :
    Form X (pair z b) := by
  simp only [test,Bool.and_eq_true] at h
  have hit (i j : Idx q) := List.all_eq_true.mp
    (List.all_eq_true.mp h.2 i (by simp)) j (by simp)
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  cases permutation h.1.1 with | intro R hR =>
  cases permutation h.1.2 with | intro C hC =>
    have eq (m : Nat) (f : Equiv.Perm (Idx q)) (he : forall i, (f i).val = idx m i.val)
        (i : Idx q) : entry m i = f i := by
      have hlt : idx m i.val < 2*q := by rw [<- he]; exact (f i).isLt
      exact Fin.ext (by simp [entry,hlt,he i])
    have hp := sign_form (perm_form hx R C) (signs u) (signs w) (signs v) (signs t)
    have e : pair z b = changed (permute (pair x a) R C)
        (signs u) (signs w) (signs v) (signs t) := by
      apply pair_eq
      . ext i j
        have f := (hit i j).1
        rw [eq r R hR,eq c C hC] at f
        exact f
      ext i j
      have f := (hit i j).2
      rw [eq r R hR,eq c C hC] at f
      exact f
    rw [e]
    exact hp

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def case2 := Input.mk #[86,89,101,149] #[169,38,146,74]

def rep8 := pair case2 (by decide +kernel : Valid 2 case2)
def rep12 := pair short3case0 (by decide +kernel : Valid 3 short3case0)
def rep16 := pair short4case0 (by decide +kernel : Valid 4 short4case0)

theorem orbit8 : Covers X rep8 #[#[1,2,4,8]] := by
  apply terminal (xs := [case2]) _ (by decide +kernel)
  intro x hx a h
  simp only [List.mem_singleton] at hx
  subst x
  exact h

theorem orbit12 : Covers X rep12 stage3x6 := by
  apply terminal (xs := short3) _ (by decide +kernel)
  intro x hx a h
  simp only [short3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  . exact h
  exact equivalent 5517840 5517840 4534800 4534800 32 0 60 3 (by decide +kernel) h

theorem orbit16 : Covers X rep16 stage4x8 := by
  apply terminal (xs := short4) _ (by decide +kernel)
  intro x hx a h
  simp only [short4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  . exact h
  . exact equivalent 1733571088 1733571088 1984246288 1984246288 32 128 252 3 (by decide +kernel) h
  . exact equivalent 1969500688 1969500688 1969500688 1969500688 128 128 0 0 (by decide +kernel) h
  . exact equivalent 1466184208 1702113808 1967534608 1952789008 96 0 252 3 (by decide +kernel) h
  . exact equivalent 1702113808 1466184208 1952789008 1967534608 192 0 250 5 (by decide +kernel) h
  exact equivalent 1450455568 1450455568 1951805968 1951805968 224 128 250 5 (by decide +kernel) h

end NearMiss.Levels.Completion.Small.Orbit
