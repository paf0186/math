import Eight.Second
import Eight.Arithmetic
import Mathlib.NumberTheory.SumFourSquares

/- Young 2612.10047, Sections 4.3 and 4.4. -/
namespace Young.Eight.Second
open Matrix OddPart

variable {I J : Type} {A B C D : Mat I} {X Y : Mat J} {p : Real}

def Entry (x : Real) : Prop := x = 0 \/ Membership.mem (unitary Real) x
def Entries (A : Mat I) : Prop := forall i j, Entry (A i j)

theorem Entry.neg {x : Real} (h : Entry x) : Entry (-x) := by
  rcases h with h | h
  . exact Or.inl (by rw [h, neg_zero])
  right
  constructor <;> simpa using h.1

theorem Entry.mul {x y : Real} (h : Entry x) (k : Entry y) : Entry (x*y) := by
  rcases h with h | h
  . exact Or.inl (by rw [h, zero_mul])
  rcases k with k | k
  . exact Or.inl (by rw [k, mul_zero])
  exact Or.inr (Submonoid.mul_mem _ h k)

theorem parts (a : Entries A) (b : Entries B) (c : Entries C) (d : Entries D) :
    Entries (realPart A C) /\ Entries (imagPart B D) := by
  constructor <;> rintro (i|i) (j|j)
  . exact a i j
  . exact c i j
  . exact (c i j).neg
  . exact a i j
  . exact b i j
  . exact d i j
  . exact d i j
  . exact (b i j).neg

variable [DecidableEq I]

theorem identityEntries : Entries (1 : Mat I) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp [Entry]

theorem signedSwap : Entries (swap I) /\ forall i, swap I i i = 0 := by
  constructor
  . rintro (i|i) (j|j)
    . exact Or.inl rfl
    . exact identityEntries i j
    . exact (identityEntries i j).neg
    . exact Or.inl rfl
  . rintro (i|i) <;> rfl

variable [Fintype I]

theorem conferenceEntries (h : ConferenceBlocks p A B) : Entries (imagPart A B) := by
  have a : Entries A := by
    intro i j
    by_cases e : i = j
    . subst j; exact Or.inl (h.diag i)
    . exact Or.inr (h.off i j e)
  have b : Entries B := fun i j => Or.inr (h.full i j)
  exact (parts a a b b).2

omit [Fintype I] in
theorem sparseEntries (h : Entries X) (k : Entries Y) : Entries (sparse (swap I) X Y) := by
  intro (i,a) (j,b)
  by_cases e : i = j
  . subst j
    simpa [sparse, signedSwap.2] using h a b
  . simpa [sparse, e] using (signedSwap.1 i j).mul (k a b)

theorem sparseAbs (h : PaleyPair C A p) (X Y : Mat J) (i j : Prod I J) :
    abs (sparse A X^T Y^T i j) = abs (sparse A X Y j i) := by
  have t : A j.1 i.1 = -A i.1 j.1 := congrArg (fun M : Mat I => M i.1 j.1) h.skew
  by_cases e : i.1 = j.1
  . cases i with | mk a b =>
    cases j with | mk c d =>
    change a = c at e
    subst c
    rfl
  . simp [sparse, t, e, Ne.symm e]

variable [DecidableEq J]

theorem matrixEntries (h : ConferenceBlocks p A B) (x : Entries X) (y : Entries Y) :
    Entries (matrix (imagPart A B) (swap I) X Y) := by
  have u : Entries (imagPart A B *K (1 : Mat J)) :=
    fun i j => (conferenceEntries h i.1 j.1).mul (identityEntries i.2 j.2)
  rintro (i|i) (j|j)
  . exact u i j
  . exact sparseEntries x y i j
  . exact sparseEntries (X:=X^T) (Y:=Y^T) (fun i j => x j i) (fun i j => y j i) i j
  . exact (u i j).neg

end Young.Eight.Second

namespace Young.Eight

theorem Dimensions.paley {x k start n e u Q : Nat} (h : Dimensions x k start n e u Q) :
    Exists fun w => 2*w = n-u /\ Odd w /\
      Exists fun A : Second.Mat (Fin w) => Exists fun B =>
        ConferenceBlocks ((n-u-1 : Nat) : Real) A B := by
  have div : Dvd.dvd 4 (n+u) := by
    rw [<- h.order]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    unfold D G
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : Dvd.dvd 4 64) _) _
  have odd := h.oddU
  rw [Nat.odd_iff] at odd
  have pos := h.prime.two_le
  let w := (n-u)/2
  have dbl : 2*w = n-u := by unfold w; omega
  have ow : Odd w := by rw [Nat.odd_iff]; omega
  refine Exists.intro w (And.intro dbl (And.intro ow ?_))
  rw [<- dbl]
  exact conferenceBlocks ow (by rw [dbl]; exact h.prime)

theorem fourSquares (u : Nat) : Exists fun a : Nat => Exists fun b : Nat =>
    Exists fun c : Nat => Exists fun d : Nat => a^2+b^2+c^2+d^2 = u+1 :=
  Nat.sum_four_squares _

end Young.Eight
