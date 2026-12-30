/- Source: claude-young-review, Review/Almost/Defs.lean. -/
import Mathlib

/-!
# Objects of almost.tex Sections 1 and 2

The parameters, ranges and the two counting functions `F_B`, `F_{B_z}`
exactly as written in almost.tex Section 1. Scale `X` is a natural
number; `Y = exp((log X)^(9/10))`, `Q = X/Y`, `Delta` the least power of
two at least `log log X`, `M = Y/Delta^2`.
-/

open Finset

namespace Review.Almost

/-- `lambda(m) = log m` on primes, zero otherwise. -/
noncomputable def lam (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

/-- The Cramer weight `C_z(m) = prod_{p <= z} (1-1/p)^(-1) 1[p does not divide m]`. -/
noncomputable def Cz (z m : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, if p ∣ m then 0 else (1 - 1 / (p : ℝ))⁻¹

noncomputable def Y (X : ℕ) : ℝ := Real.exp (Real.log X ^ (9 / 10 : ℝ))

noncomputable def Q (X : ℕ) : ℝ := X / Y X

/-- The least power of two at least `log log X`. -/
noncomputable def Δ (X : ℕ) : ℕ := 2 ^ Nat.clog 2 ⌈Real.log (Real.log X)⌉₊

noncomputable def M (X : ℕ) : ℝ := Y X / (Δ X : ℝ) ^ 2

/-- The parameter conditions of almost.tex Section 1 on `(q, L, v)`. -/
def Adm (X q L v : ℕ) : Prop :=
  7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X ∧ 2.5 * Y X ≤ v ∧ (v : ℝ) ≤ 2.6 * Y X ∧
    Q X / 10 ≤ q ∧ (q : ℝ) ≤ Q X / 3 ∧ Odd L ∧ v % Δ X = L % Δ X ∧ (q + 3) % (2 * Δ X) = 0

open Classical in
/-- All admissible triples `(q, L, v)` (a finite box containing them). -/
noncomputable def adm (X : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    ((range (2 * X + 1)) ×ˢ (range (2 * X + 1)) ×ˢ (range (2 * X + 1))).filter
      fun x => Adm X x.1 x.2.1 x.2.2

/-- The prime weight `B(L, v) = lambda(2v-1) lambda(2L-4v-1)`. -/
noncomputable def B (L v : ℕ) : ℝ := lam (2 * v - 1) * lam (2 * L - 4 * v - 1)

/-- The model weight `B_z(L, v) = C_z(2v-1) C_z(2L-4v-1)`. -/
noncomputable def Bz (z L v : ℕ) : ℝ := Cz z (2 * v - 1) * Cz z (2 * L - 4 * v - 1)

open Classical in
/-- `F_w(n) = sum_{qL + 2v = n} lambda(q) lambda(2L-1) w(L, v)` over admissible
triples. -/
noncomputable def F (w : ℕ → ℕ → ℝ) (X n : ℕ) : ℝ :=
    ∑ x ∈ (adm X).filter (fun x => x.1 * x.2.1 + 2 * x.2.2 = n),
      lam x.1 * lam (2 * x.2.1 - 1) * w x.2.1 x.2.2

/-- (replace) of almost.tex: the normalized mean square of `F_B - F_{B_z}`
tends to zero, `z -> infinity` after `X -> infinity`. -/
def Replace : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ z : ℕ in Filter.atTop, ∀ᶠ X : ℕ in Filter.atTop,
    ∑ n ∈ Icc X (2 * X), (F B X n - F (Bz z) X n) ^ 2 ≤ η * X * M X ^ 2

/-- (model) of almost.tex: few odd `n` have small model count, in the
stated order of limits. -/
def Model : Prop :=
  ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ z : ℕ in Filter.atTop, ∀ᶠ X : ℕ in Filter.atTop,
    ((((Icc X (2 * X)).filter fun n => Odd n ∧ F (Bz z) X n < ε * M X).card : ℕ) : ℝ) ≤ η * X

theorem lam_nonneg (m : ℕ) : 0 ≤ lam m := by
  unfold lam; split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · rfl

theorem prime_of_lam_ne {m : ℕ} (h : lam m ≠ 0) : m.Prime := by
  unfold lam at h; split_ifs at h with hp
  · exact hp
  · exact absurd rfl h

theorem Cz_nonneg (z m : ℕ) : 0 ≤ Cz z m := by
  unfold Cz
  refine prod_nonneg fun p hp => ?_
  split_ifs
  · rfl
  · have : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    have : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; exact this
    positivity

end Review.Almost
