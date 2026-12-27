/- Source: claude-lean-analytic, Young/Explicit3/ArcHyp.lean. -/
/-
The hypotheses of `major_approx` for the sums of Appendix A, from `BMOR12`, with
`T = 128 Q`, `η = 2 · 10 T² (2 + 2E)` and `W = 45 Y`.
-/
import WithBV.Explicit3.SingSeries
import Mathlib.NumberTheory.Chebyshev
import WithBV.Circle.LinFinal

open Real Complex Finset
open RHDirect.Vinogradov Young.Explicit3.RM

namespace Young.Explicit3

noncomputable section

theorem log4_lt : Real.log 4 < 1.3863 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9; push_cast; linarith

theorem sum_log_primes_le (s : Finset ℕ) (n : ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≤ n) :
    ∑ p ∈ s, Real.log p ≤ 1.3863 * n := by
  have sub : s ⊆ (Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨pr, pn⟩ := hs p hp
    rw [Nat.floor_natCast]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos, pn⟩, pr⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log p) sub (fun p hp _ => by
    have := (mem_filter.mp hp).2.one_lt.le
    exact Real.log_nonneg (by exact_mod_cast this))
  have t : ∑ p ∈ (Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime, Real.log p = Chebyshev.theta n := rfl
  rw [t] at h
  have := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have := log4_lt
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem norm_S_le' (m : ℕ) (α : ℝ) : ‖S m α‖ ≤ 1.3863 * m := by
  unfold S
  refine (norm_sum_le _ _).trans ?_
  have : ∀ p ∈ (range (m + 1)).filter Nat.Prime,
      ‖(Real.log p : ℂ) * RHDirect.Vinogradov.e ((p : ℝ) * α)‖ = Real.log p := by
    intro p hp
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))]
  rw [sum_congr rfl this]
  exact sum_log_primes_le _ m fun p hp =>
    ⟨(mem_filter.mp hp).2, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)⟩

theorem norm_F_le'' (lo hi : ℕ) (α : ℝ) : ‖Young.Linear.F lo hi α‖ ≤ 1.3863 * hi := by
  unfold Young.Linear.F
  refine (norm_sum_le _ _).trans ?_
  have : ∀ p ∈ Young.Linear.P1 lo hi,
      ‖(Real.log p : ℂ) * RHDirect.Vinogradov.e ((p : ℝ) * α)‖ = Real.log p := by
    intro p hp
    have pr := (mem_filter.mp hp).2.1
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (Real.log_nonneg (by exact_mod_cast pr.one_lt.le))]
  rw [sum_congr rfl this]
  exact sum_log_primes_le _ hi fun p hp =>
    ⟨(mem_filter.mp hp).2.1, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩

theorem arcHyp_bmor (hB : BMOR12) {lo1 hi1 lo2 hi2 m N : ℕ} {Y Q X0 E : ℝ}
    (hY : 7 ≤ Y) (hNY : Y ≤ 2 * N) (hQ : 1 ≤ Q)
    (hX : ∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ 4 * Q → x0 q' ≤ X0) (hX4 : x0 4 ≤ X0)
    (h1 : 2 ≤ lo1) (h1' : lo1 ≤ hi1) (h1'' : (hi1 : ℝ) ≤ 4 * Y)
    (h2 : 2 ≤ lo2) (h2' : lo2 ≤ hi2) (h2'' : (hi2 : ℝ) ≤ 6 * Y)
    (hm : 2 ≤ m) (hmY : (m : ℝ) ≤ 32 * Y)
    (hE : EB lo1 X0 ≤ E ∧ EB hi1 X0 ≤ E ∧ EB lo2 X0 ≤ E ∧ EB hi2 X0 ≤ E ∧ EB m X0 ≤ E) :
    ArcHyp lo1 hi1 lo2 hi2 m N Q (2 * (10 * (128 * Q) ^ 2 * (2 + 2 * E))) (45 * Y) := by
  intro q hq a ha β hβ
  have q1 : 1 ≤ q := (mem_Icc.mp hq).1
  have qQ : (q : ℝ) ≤ Q := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by linarith))
  have Npos : (0 : ℝ) < N := by linarith
  have Yβ : Y * |β| ≤ 2 * Q := by
    rw [le_div_iff₀ Npos] at hβ; nlinarith [abs_nonneg β]
  set T := 128 * Q
  have T1 : 1 ≤ T := by unfold T; linarith
  have qT : 4 * (q : ℝ) ≤ T := by unfold T; linarith
  have hXq : ∀ q', 1 ≤ q' → q' ≤ 4 * q → x0 q' ≤ X0 := fun q' a b => hX q' a (by
    have : (q' : ℝ) ≤ 4 * q := by exact_mod_cast b
    linarith)
  have E0 : 0 ≤ E := le_trans (EB_nonneg (le_trans (x0_pos 4).le hX4)) hE.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact F_approx_bmor hB h1' q1 T1 qT (by nlinarith [abs_nonneg β]) hXq hX4 h1 ⟨hE.1, hE.2.1⟩
  · refine F2_approx_bmor hB h2' q1 T1 qT ?_ hXq hX4 h2 ⟨hE.2.2.1, hE.2.2.2.1⟩
    rw [abs_mul, abs_two]; nlinarith [abs_nonneg β]
  · have h := S_approx_bmor hB q1 (Nat.coprime_comm.mp (mem_filter.mp ha).2 |>.symm) T1
      (by linarith) (by nlinarith [abs_nonneg β]) (hX q q1 (by linarith)) hX4 hm
    refine h.trans ?_
    have : 0 ≤ 10 * T ^ 2 := by positivity
    nlinarith [hE.2.2.2.2]
  · have := norm_F_le'' lo2 hi2 (2 * ((a : ℝ) / q + β)); nlinarith
  · have := norm_S_le' m ((a : ℝ) / q + β); nlinarith
  · rw [norm_mul]
    have k := Young.Linear.norm_kappa_le a q
    have v := Young.Linear.norm_V_le_card lo1 hi1 β
    have : ‖Young.Linear.kappa a q‖ * ‖Young.Linear.V lo1 hi1 β‖ ≤ 1 * hi1 :=
      mul_le_mul k v (norm_nonneg _) zero_le_one
    linarith
  · rw [norm_mul]
    have k := Young.Linear.norm_kappa_le (Young.Linear.a2 a q) (Young.Linear.q2 a q)
    have v := Young.Linear.norm_V_le_card lo2 hi2 (2 * β)
    have : ‖Young.Linear.kappa2 a q‖ * ‖Young.Linear.V lo2 hi2 (2 * β)‖ ≤ 1 * hi2 :=
      mul_le_mul k v (norm_nonneg _) zero_le_one
    linarith

end

end Young.Explicit3
