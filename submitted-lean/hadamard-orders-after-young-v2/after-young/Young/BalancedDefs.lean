import Young.Three

open ButsonTowers.ShortIntervalBound
namespace Young.Explicit.Balanced

noncomputable def topIndex := Classical.choose (show ∃ n : ℕ, n = 31990 from ⟨_,rfl⟩)
theorem topIndex_eq : topIndex = 31990 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 31990 from ⟨_,rfl⟩)
noncomputable def cap : ℕ := 2^(2^topIndex : ℕ)

def Rep (q R H w e : ℕ) : Prop :=
  ∃ P : ℕ, Odd P ∧ P ≡ q [MOD 2^R] ∧ P < 2^(H*R) ∧ PacketAt w (2^e*P)

def Residues : Prop := ∀ q R : ℕ, Odd q → 1 ≤ R → R ≤ cap → Rep q R 5 2071 (R/25)

def Short : Prop := ∀ q R : ℕ, Odd q → 1 ≤ R → R ≤ cap → Rep q R 9 2075 3

def Weak : Prop := ∀ q : ℕ, 0 < q → q < 2^cap →
  ∃ e : ℕ, 1000*e ≤ 9*(q.log2+1) ∧ PacketAt 6209 (2^e*q)

def Exact : Prop := ∀ n : ℕ, 0 < n → n < 2^cap → PacketAt 8293 n

end Young.Explicit.Balanced
