import Young.Balanced

open Finset ButsonTowers.ShortIntervalBound
open scoped Classical
namespace Young.Explicit.Two

def GoodAt (w m : ℕ) := ∃ e : ℕ, 1000*e ≤ 9*(m.log2+1) ∧ PacketAt w (2^e*m)
def Good := GoodAt 1839
def Short := ∀ q R : ℕ, Odd q → 1 ≤ R → R ≤ Balanced.cap → Balanced.Rep q R 9 925 3
def Weak := Balanced.Stage 2759 Balanced.cap 9
def Exact := ∀ n : ℕ, 0 < n → n < 2^Balanced.cap → PacketAt 3693 n

noncomputable def badAt (w v : ℕ) :=
  (Ico (2^(v-1)) (2^v)).filter fun m => ¬GoodAt w m
noncomputable def missedAt (w s : ℕ) :=
  (Ico (2^(s-1)) (2^s)).filter fun z => ¬PacketAt w z
def FewAt (w : ℕ) : Prop := ∀ v : ℕ, 1 ≤ v → v ≤ Balanced.cap → (badAt w v).card*v^11 ≤ 2^v

noncomputable def bad := badAt 1839
noncomputable def missed := missedAt 2775
def Few := FewAt 1839

end Young.Explicit.Two
