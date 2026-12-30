import Young.Smooth

namespace Young.Explicit

/-- Keep the tower symbolic during kernel reduction. -/
noncomputable def towerIndex := Classical.choose (show ∃ n : ℕ, n = 7900000 from ⟨_,rfl⟩)

theorem towerIndex_eq : towerIndex = 7900000 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 7900000 from ⟨_,rfl⟩)

noncomputable def secondIndex := Classical.choose (show ∃ n : ℕ, n = 8000000 from ⟨_,rfl⟩)

theorem secondIndex_eq : secondIndex = 8000000 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 8000000 from ⟨_,rfl⟩)

noncomputable def bits : ℕ → ℕ
  | 0 => 3900
  | 1 => 2^30
  | 2 => 2^secondIndex
  | 3 => 2^(2^towerIndex : ℕ)
  | j+4 => 2^(bits (j+3)/130)

def W : ℕ → ℕ
  | 0 => 1491
  | j+1 => 6*W j+5

def G : ℕ → ℕ
  | 0 => 7801
  | j+1 => G j+2*W (j+1)+4

noncomputable def delta (j : ℕ) : ℝ := (2 - 1/(2:ℝ)^j)/100

end Young.Explicit
