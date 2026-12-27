/- Source: claude-six-products, Young/Six/Defs.lean. -/
import Young.Fourier

/-!
# Filler sets for the two-product construction

This variant of Young.Six.Setup allows a small set of missing fillers.
The original full-interval setup and its theorems stay unchanged.

`h` is the number of products: 6 (smaller-full.tex) or 3 (three.tex).
The scale is `N = 2m/h`, so `m/N = h/2`.

`Setup` is the output of Section 1: a set `P` of primes in a short interval
below `b`, from which the law of `A = F p_1 ... p_k` is built.  Each `Prop`
below is one displayed estimate of Section 2, stated for this law.
-/

open Real Finset MeasureTheory

namespace Young.Filler

/-- `e(x) = exp(2 pi i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

section params
variable (h m : ℕ)

noncomputable def N : ℝ := 2 * m / h
noncomputable def X : ℝ := √(N h m)
noncomputable def t : ℝ := logb 2 (X h m)
noncomputable def r : ℕ := ⌈64 * logb 2 (t h m)⌉₊
noncomputable def P0 : ℕ := 2 ^ r h m
/-- Arcs have denominators up to `Q` and radius `2Q/N`. -/
noncomputable def Q : ℝ := X h m ^ (0.4 : ℝ)

end params

/-- The full filler interval `[D0/2, D0]` for the parameters `h, m, b`. -/
noncomputable def FullF (h m b : ℕ) : Finset ℕ :=
  Icc ⌈X h m / (b : ℝ) ^ (⌊t h m / logb 2 b⌋₊ - 1) / 2⌉₊
    ⌊X h m / (b : ℝ) ^ (⌊t h m / logb 2 b⌋₊ - 1)⌋₊

/-- Section 1: the primes and the right endpoint `b` of their interval. -/
structure Setup where
  h : ℕ
  m : ℕ
  b : ℕ
  P : Finset ℕ
  h_cases : h = 3 ∨ h = 6
  large : 3900 < m.log2 + 1
  prime : ∀ p ∈ P, p.Prime
  gt : ∀ p ∈ P, P0 h m < p
  le : ∀ p ∈ P, p ≤ b
  b_le : b ≤ 2 * P0 h m
  lower : ∀ p ∈ P, (b : ℝ) * (1 - r h m / (100 * t h m)) ≤ p
  card : (P0 h m : ℝ) / (202 * t h m) ≤ P.card
  /-- The filler values: all of `[D0/2, D0]`, or a subset missing at most 1/16 of it. -/
  F : Finset ℕ
  F_sub : F ⊆ FullF h m b
  F_big : (FullF h m b).card ≤ F.card + (FullF h m b).card / 16

namespace Setup
variable (σ : Setup)

/-- `r` as a field-notation shorthand. -/
noncomputable abbrev r' : ℕ := r σ.h σ.m

noncomputable def k : ℕ := ⌊t σ.h σ.m / logb 2 σ.b⌋₊ - 1
noncomputable def D0 : ℝ := X σ.h σ.m / (σ.b : ℝ) ^ σ.k
/-- The full filler interval; the filler `F` is uniform on `σ.F ⊆ Ffull`. -/
noncomputable def Ffull : Finset ℕ := FullF σ.h σ.m σ.b

theorem Ffull_eq : σ.Ffull = Icc ⌈σ.D0 / 2⌉₊ ⌊σ.D0⌋₊ := rfl
/-- Prime tuples `(p_1, ..., p_k)`. -/
noncomputable def Pi : Finset (Fin σ.k → ℕ) := Fintype.piFinset fun _ => σ.P
/-- The sample space of `A`, with the uniform measure. -/
noncomputable def Ω : Finset (ℕ × (Fin σ.k → ℕ)) := σ.F ×ˢ σ.Pi
noncomputable def A (ω : ℕ × (Fin σ.k → ℕ)) : ℕ := ω.1 * ∏ i, ω.2 i

/-- Probability of an event under the uniform law on `Ω`. -/
noncomputable def prob (p : ℕ × (Fin σ.k → ℕ) → Prop) [DecidablePred p] : ℝ :=
  ((σ.Ω.filter p).card : ℝ) / σ.Ω.card

/-- `U(θ) = E e(θ A A')`. -/
noncomputable def U (θ : ℝ) : ℂ :=
  (∑ ω ∈ σ.Ω, ∑ ω' ∈ σ.Ω, e (θ * ((σ.A ω * σ.A ω' : ℕ) : ℝ))) / (σ.Ω.card : ℂ) ^ 2

/-- `V = p_1 ... p_k / b^k`. -/
noncomputable def V (q : Fin σ.k → ℕ) : ℝ := (∏ i, (q i : ℝ)) / (σ.b : ℝ) ^ σ.k

/-- The continuous model `Imod(u) = I(u) = E e(u A_0 A_0')`, `A_0 = V F_0`, `F_0` uniform on `[1/2,1]`. -/
noncomputable def Imod (u : ℝ) : ℂ :=
  (∑ q ∈ σ.Pi, ∑ q' ∈ σ.Pi,
      ∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1,
        4 * e (u * σ.V q * σ.V q' * x * y)) / (σ.Pi.card : ℂ) ^ 2

/-- Elementary facts about the Section 1 parameters, proved in `Section1.lean`. -/
structure Basic : Prop where
  t_gt : 1900 < t σ.h σ.m
  X_eq : X σ.h σ.m = 2 ^ t σ.h σ.m
  N_eq : N σ.h σ.m = X σ.h σ.m ^ 2
  r_ge : 690 ≤ σ.r'
  r_lo : 64 * logb 2 (t σ.h σ.m) ≤ σ.r'
  r_hi : (σ.r' : ℝ) ≤ 64 * logb 2 (t σ.h σ.m) + 1
  P0_lt_b : P0 σ.h σ.m < σ.b
  k_pos : 1 ≤ σ.k
  kr_le : (σ.k : ℝ) * σ.r' ≤ t σ.h σ.m
  b_le_D0 : (σ.b : ℝ) ≤ σ.D0
  D0_lt : σ.D0 < (σ.b : ℝ) ^ 2
  P_nonempty : σ.P.Nonempty
  F_mem : ∀ f ∈ σ.F, σ.D0 / 2 ≤ f ∧ (f : ℝ) ≤ σ.D0
  F_card : σ.D0 / 3 ≤ σ.F.card
  V_mem : ∀ q ∈ σ.Pi, 0.99 ≤ σ.V q ∧ σ.V q ≤ 1

/-! ### The estimates of Sections 1 and 2 -/

/-- Section 1, atom bound. -/
def AtomBound : Prop :=
  ∀ a : ℕ, σ.prob (fun ω => σ.A ω = a) ≤ X σ.h σ.m ^ (-0.95 : ℝ)

/-- Section 1, (1). -/
def JointBound : Prop :=
  ∀ (a d : ℕ) (L y : ℝ), 1 ≤ d → 1 ≤ L → d * L ≤ X σ.h σ.m ^ (0.9 : ℝ) →
    σ.prob (fun ω => σ.A ω ≡ a [MOD d] ∧ y ≤ σ.A ω / X σ.h σ.m ∧
      σ.A ω / X σ.h σ.m ≤ y + 1 / L) ≤ 18 * (d * L) ^ (-0.89 : ℝ)

/-- Section 2, (3). -/
def ArcDecay : Prop :=
  ∀ (a : ℤ) (d : ℕ) (u : ℝ), 1 ≤ d → (d : ℝ) ≤ Q σ.h σ.m → Int.gcd a d = 1 →
    |u| ≤ 2 * Q σ.h σ.m →
    ‖σ.U (a / d + u / N σ.h σ.m)‖ ≤ 2 ^ 12 * (d * (1 + |u|)) ^ (-0.39 : ℝ)

/-- `θ` lies within `2Q/N` of a fraction with denominator at most `Q`. -/
def OnArc (h m : ℕ) (θ : ℝ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), 1 ≤ d ∧ (d : ℝ) ≤ Q h m ∧ |θ - a / d| ≤ 2 * Q h m / N h m

/-- Section 2, away from the arcs. -/
def OffArc : Prop :=
  ∀ θ : ℝ, ¬ OnArc σ.h σ.m θ → ‖σ.U θ‖ ^ 2 ≤ X σ.h σ.m ^ (-0.27 : ℝ)

/-- Section 2, Parseval (six products). -/
def Energy : Prop :=
  ∫ θ in (0 : ℝ)..1, ‖σ.U θ‖ ^ 2 ≤
    X σ.h σ.m ^ (-3.8 : ℝ) * (2 * X σ.h σ.m ^ 2 * (1 + Real.log (X σ.h σ.m)))

/-- Section 2, (4), with `T = 2^330`. -/
def SmallDenominators : Prop :=
  ∀ (a : ℤ) (d : ℕ) (u : ℝ), 1 ≤ d → Int.gcd a d = 1 → d * (1 + |u|) ≤ 2 ^ 330 →
    ‖σ.U (a / d + u / N σ.h σ.m) - σ.Imod u / d‖ ≤ 2 ^ 10 * (d * (1 + |u|)) / σ.D0

/-- Section 2, decay of the model. -/
def IDecay : Prop := ∀ u : ℝ, ‖σ.Imod u‖ ≤ 4 / (1 + |u|)

/-- Section 2, the singular integral: density at `h/2` of a sum of `h` model products. -/
def MainTerm : Prop :=
  2 ^ (-21 : ℤ) ≤ (∫ u : ℝ, σ.Imod u ^ σ.h * e (-(σ.h / 2 * u))).re

/-- Section 2, (2): the conclusion. -/
def CirclePos : Prop :=
  0 < (∫ θ in (0 : ℝ)..1, σ.U θ ^ σ.h * e (-(σ.m * θ))).re

end Setup
end Young.Filler
