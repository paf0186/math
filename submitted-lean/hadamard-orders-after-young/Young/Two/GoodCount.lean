/- Source: claude-six-products and codex-young-two, Young/Two/GoodCount.lean. -/
import Young.Two.GoodSetup
import Young.GolayLevels

/-!
# two.tex Section 1: few bad primes and fillers

From `FewW G Bp`: the bad integers in `[⌈D/2⌉, ⌊D⌋]` lie in two bit ranges, so
`bad · s^11 ≤ 12 · card`; the bad primes in `(2^r, 2^(r+1)]` have `r+1` bits.
-/

open Real Finset
open Young.Explicit.GolayLevels
open scoped Classical

namespace Young.Filler

theorem log2_bounds {A : ℕ} (hA : 0 < A) : 2 ^ A.log2 ≤ A ∧ A < 2 ^ (A.log2 + 1) :=
  ⟨(Nat.le_log2 hA.ne').mp le_rfl, (Nat.log2_lt hA.ne').mp (Nat.lt_succ_self _)⟩

/-- Bad values in `[⌈D/2⌉, ⌊D⌋]`. -/
theorem filler_bad (G : ℕ → Prop) {Bp : ℕ} (few : FewW G Bp) {D : ℝ}
    (hD : 2 ^ 8 ≤ D) (hB : (⌈D / 2⌉₊).log2 + 2 ≤ Bp) :
    (((Icc ⌈D / 2⌉₊ ⌊D⌋₊).filter fun f => ¬ G f).card : ℝ) * ((⌈D / 2⌉₊).log2 + 1 : ℕ) ^ 11 ≤
      12 * (Icc ⌈D / 2⌉₊ ⌊D⌋₊).card := by
  classical
  set A := ⌈D / 2⌉₊
  set B := ⌊D⌋₊
  set s := A.log2 + 1
  have hA1 : D / 2 ≤ A := Nat.le_ceil _
  have hA2 : (A : ℝ) < D / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hB1 : (B : ℝ) ≤ D := Nat.floor_le (by linarith)
  have hB2 : D < B + 1 := Nat.lt_floor_add_one _
  have hA0 : 0 < A := by
    have : (0 : ℝ) < A := by linarith
    exact_mod_cast this
  obtain ⟨hs1, hs2⟩ := log2_bounds hA0
  have hBA : B ≤ 2 * A := by
    have : (B : ℝ) ≤ 2 * A := by linarith
    exact_mod_cast this
  have hBA2 : 2 * A ≤ B + 2 := by
    have : (2 * A : ℝ) < B + 3 := by push_cast; linarith
    have : 2 * A < B + 3 := by exact_mod_cast this
    omega
  -- the bad set lies in two bit ranges
  have hsub : (Icc A B).filter (fun f => ¬ G f) ⊆ badG G s ∪ badG G (s + 1) := by
    intro f hf
    rw [mem_filter, mem_Icc] at hf
    rw [mem_union, badG, badG, mem_filter, mem_filter, mem_Ico, mem_Ico]
    by_cases h : f < 2 ^ s
    · left
      refine ⟨⟨?_, h⟩, hf.2⟩
      simp only [s, Nat.add_sub_cancel]; omega
    · right
      refine ⟨⟨by simp only [Nat.add_sub_cancel]; omega, ?_⟩, hf.2⟩
      rw [pow_succ]
      have : 2 ^ s = 2 * 2 ^ A.log2 := by simp only [s]; ring
      omega
  have hs1' : 1 ≤ s := by omega
  have f1 := few s hs1' (by omega)
  have f2 := few (s + 1) (by omega) (by omega)
  have hcard : (((Icc A B).filter fun f => ¬ G f).card) ≤ (badG G s).card + (badG G (s + 1)).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  -- `(s+1)^11 ≥ s^11`
  have hpow : s ^ 11 ≤ (s + 1) ^ 11 := Nat.pow_le_pow_left (by omega) 11
  have h2 : (badG G (s + 1)).card * s ^ 11 ≤ 2 ^ (s + 1) :=
    le_trans (Nat.mul_le_mul_left _ hpow) f2
  have htot : ((Icc A B).filter fun f => ¬ G f).card * s ^ 11 ≤ 3 * 2 ^ s := by
    calc ((Icc A B).filter fun f => ¬ G f).card * s ^ 11
        ≤ ((badG G s).card + (badG G (s + 1)).card) * s ^ 11 := Nat.mul_le_mul_right _ hcard
      _ = (badG G s).card * s ^ 11 + (badG G (s + 1)).card * s ^ 11 := by ring
      _ ≤ 2 ^ s + 2 ^ (s + 1) := add_le_add f1 h2
      _ = 3 * 2 ^ s := by ring
  -- the interval has at least `2^(s-2)` elements
  have hcardI : (Icc A B).card = B + 1 - A := Nat.card_Icc A B
  have hs2' : 2 ≤ s := by
    by_contra hlt
    have : A.log2 = 0 := by omega
    rw [this] at hs2
    have : (A : ℝ) < 2 := by exact_mod_cast hs2
    linarith
  have hI : 3 * 2 ^ s ≤ 12 * (Icc A B).card := by
    rw [hcardI]
    have e : 2 ^ s = 2 ^ 2 * 2 ^ (s - 2) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ A.log2 = 2 * 2 ^ (s - 2) := by rw [← pow_succ']; congr 1; omega
    omega
  have := htot.trans hI
  exact_mod_cast this

/-- Bad primes in `(2^r, 2^(r+1)]` have `r+1` bits. -/
theorem prime_bad (G : ℕ → Prop) {Bp r : ℕ} (few : FewW G Bp) (hr : 1 ≤ r)
    (hrB : r + 1 ≤ Bp) :
    ((Ioc (2 ^ r) (2 * 2 ^ r)).filter (fun p => p.Prime ∧ ¬ G p)).card * (r + 1) ^ 11 ≤
      2 ^ (r + 1) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (few (r + 1) (by omega) hrB)
  intro p hp
  rw [mem_filter, mem_Ioc] at hp
  rw [badG, mem_filter, mem_Ico, Nat.add_sub_cancel]
  refine ⟨⟨hp.1.1.le, ?_⟩, hp.2.2⟩
  rw [pow_succ]
  rcases lt_or_eq_of_le hp.1.2 with h | h
  · omega
  · exfalso
    have hp2 := hp.2.1
    rw [h] at hp2
    have h1 : 2 ^ r ≠ 1 := by
      have := Nat.one_lt_two_pow (n := r) (by omega); omega
    exact Nat.not_prime_mul (by norm_num) h1 hp2

end Young.Filler
