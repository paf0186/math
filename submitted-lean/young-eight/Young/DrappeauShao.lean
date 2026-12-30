/- Source: claude-review-base, DrappeauShao.lean. -/
import Young.AppendixA
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Drappeau and Shao, "Weyl sums, mean value estimates, and Waring's problem
with friable numbers", Acta Arith. 176 (2016), Theorem 1.1 with k = 2 and
s(2) = 5 (arXiv 1602.07885v1): there is κ such that every sufficiently large N
is n₁² + ... + n₅² with each nⱼ in S(N^(1/2), (log N)^κ), the positive integers
at most N^(1/2) all of whose prime factors are at most (log N)^κ. Stated as a
hypothesis: no Lean proof is known. -/

namespace Young.AppendixA

def DrappeauShaoSquares : Prop :=
  ∃ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ n : Fin 5 → ℕ, ∑ j, n j ^ 2 = N ∧
    ∀ j, 1 ≤ n j ∧ (n j : ℝ) ≤ Real.sqrt N ∧
      ∀ p : ℕ, p.Prime → p ∣ n j → (p:ℝ) ≤ Real.log N ^ κ

theorem fiveLogSmooth_of_drappeauShao (h : DrappeauShaoSquares) :
    ∃ κ n₀ : ℕ, 1 ≤ κ ∧ FiveLogSmooth κ n₀ := by
  obtain ⟨κ, N₀, hN⟩ := h
  refine ⟨⌈κ⌉₊ + 1, max N₀ 3, by omega, fun N hN' => ?_⟩
  obtain ⟨n, sum, hn⟩ := hN N (le_of_max_le_left hN')
  have N3 : (3:ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN'
  have log1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans N3
  refine ⟨List.ofFn n, by simp, by simp, ?_, ?_⟩
  · rw [← sum]; simp [Fin.sum_univ_five]; ring
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨(hn j).1, fun p hp hd => ?_⟩
    refine ((hn j).2.2 p hp hd).trans ?_
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le log1
    push_cast
    linarith [Nat.le_ceil κ]

end Young.AppendixA

namespace Young.AppendixA
open ButsonTowers.ShortIntervalLengths

/-- Drappeau and Shao, Theorem 2.4 with k = 1, s = 3 (with Propositions 8.2
and 8.4 for positivity; this case is Harper's theorem): there is κ such that
every sufficiently large N is n₁ + n₂ + n₃ with each nⱼ in S(N, (log N)^κ).
No Lean proof is known. -/
def DrappeauShaoThree : Prop :=
  ∃ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ n : Fin 3 → ℕ, ∑ j, n j = N ∧
    ∀ j, 1 ≤ n j ∧ n j ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ n j → (p:ℝ) ≤ Real.log N ^ κ

theorem threeLogSmooth_of_drappeauShao (h : DrappeauShaoThree) :
    ∃ κ n₀ : ℕ, ThreeLogSmooth κ n₀ := by
  obtain ⟨κ, N₀, hN⟩ := h
  refine ⟨⌈κ⌉₊ + 1, max N₀ 3, fun N hN' => ?_⟩
  obtain ⟨n, sum, hn⟩ := hN N (le_of_max_le_left hN')
  have N3 : (3:ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN'
  have log1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans N3
  refine ⟨n 0, n 1, n 2, by rw [← sum]; simp [Fin.sum_univ_three], ?_⟩
  intro u hu
  have key : ∀ j, 0 < n j ∧ ∀ p : ℕ, p.Prime → p ∣ n j → (p:ℝ) ≤ Real.log N ^ (⌈κ⌉₊ + 1) := by
    intro j
    refine ⟨(hn j).1, fun p hp hd => ((hn j).2.2 p hp hd).trans ?_⟩
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le log1
    push_cast; linarith [Nat.le_ceil κ]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact key 0
  · exact key 1
  · exact key 2

end Young.AppendixA
