/- Source: claude-lean-analytic, Young/Analytic/ArithSieve2.lean. -/
/-
The arithmetic large sieve with numerator `N + 5 Q² (log₂ Q + 2)`, from
claude-review-cutoff's additive large sieve (`ReviewLargeSieve.additive_large_sieve`)
and Montgomery's inequality (`Young.Sieve2.montgomery`).
-/
import WithBV.ArithSieve
import WithBV.ReviewLargeSieve

open Real Complex Finset
open RHDirect.Vinogradov

namespace Young.Sieve2

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

theorem ee_eq (x : ℝ) : ReviewLargeSieve.ee x = ee x := by
  unfold ReviewLargeSieve.ee RHDirect.Vinogradov.e
  congr 1; push_cast; ring

/-- Sums over `farey Q` as double sums over `q ≤ Q` and reduced `a < q`. -/
theorem sum_farey (Q : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ ReviewLargeSieve.farey Q, f p.1 p.2 =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), f q a := by
  unfold ReviewLargeSieve.farey
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  have hqQ := (mem_Icc.mp hq).2
  rw [sum_filter]
  have u : range Q = range q ∪ Ico q Q := by
    ext a; simp only [mem_range, mem_union, mem_Ico]; omega
  have d : Disjoint (range q) (Ico q Q) := by
    rw [disjoint_left]; intro a h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
  rw [u, sum_union d, sum_eq_zero (s := Ico q Q) (fun a ha => by
    rw [if_neg]; simp only [mem_Ico] at ha; omega), add_zero]
  refine sum_congr rfl fun a ha => ?_
  simp only [mem_range] at ha
  simp [ha]

/-- The additive large sieve over reduced fractions for a set of integers in `(M, M+N]`,
numerator `N + 5 Q² (log₂ Q + 2)`. -/
theorem additive_bridge' (A : Finset ℤ) (M : ℤ) {N Q : ℕ} (hA : ∀ n ∈ A, M < n ∧ n ≤ M + N)
    (hQ : 1 ≤ Q) (c : ℤ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q)‖ ^ 2 ≤
      ((N : ℝ) + 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 2)) * ∑ n ∈ A, ‖c n‖ ^ 2 := by
  set a' : ℕ → ℂ := fun k => if (M + 1 + k : ℤ) ∈ A then c (M + 1 + k) else 0
  have shift : ∀ x : ℝ, T A c x = ee (((M + 1 : ℤ) : ℝ) * x) * ∑ k ∈ range N, a' k * ee ((k : ℝ) * x) := by
    intro x
    unfold T
    rw [mul_sum]
    symm
    rw [← sum_filter_add_sum_filter_not (range N) (fun k : ℕ => (M + 1 + k : ℤ) ∈ A)]
    rw [sum_eq_zero (s := (range N).filter fun k : ℕ => ¬ (M + 1 + k : ℤ) ∈ A)
      (fun k hk => by simp [a', (mem_filter.mp hk).2]), add_zero]
    refine sum_nbij' (fun k => M + 1 + k) (fun n => (n - M - 1).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_coe, mem_filter] at hk ⊢; exact hk.2
    · intro n hn
      obtain ⟨h1, h2⟩ := hA n hn
      simp only [mem_coe, mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [show M + 1 + ((n - M - 1).toNat : ℤ) = n by omega]; exact hn
    · intro k _; show (M + 1 + (k : ℤ) - M - 1).toNat = k; omega
    · intro n hn; have := (hA n hn).1; show M + 1 + ((n - M - 1).toNat : ℤ) = n; omega
    · intro k hk
      simp only [mem_coe, mem_filter] at hk
      simp only [a', if_pos hk.2]
      rw [mul_left_comm, ← e_add]
      congr 2; push_cast; ring
  have mass : ∑ n ∈ A, ‖c n‖ ^ 2 = ∑ k ∈ range N, ‖a' k‖ ^ 2 := by
    rw [← sum_filter_add_sum_filter_not (range N) (fun k : ℕ => (M + 1 + k : ℤ) ∈ A)]
    rw [sum_eq_zero (s := (range N).filter fun k : ℕ => ¬ (M + 1 + k : ℤ) ∈ A)
      (fun k hk => by simp [a', (mem_filter.mp hk).2]), add_zero]
    symm
    refine sum_nbij' (fun k => M + 1 + k) (fun n => (n - M - 1).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_coe, mem_filter] at hk ⊢; exact hk.2
    · intro n hn
      obtain ⟨h1, h2⟩ := hA n hn
      simp only [mem_coe, mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [show M + 1 + ((n - M - 1).toNat : ℤ) = n by omega]; exact hn
    · intro k _; show (M + 1 + (k : ℤ) - M - 1).toNat = k; omega
    · intro n hn; have := (hA n hn).1; show M + 1 + ((n - M - 1).toNat : ℤ) = n; omega
    · intro k hk
      simp only [mem_coe, mem_filter] at hk
      simp only [a', if_pos hk.2]
  have ls := ReviewLargeSieve.additive_large_sieve N Q hQ a'
  rw [← mass] at ls
  refine le_trans (le_of_eq ?_) ls
  have hs := sum_farey Q (fun q a => ‖∑ n ∈ range N, a' n * ReviewLargeSieve.ee (n * ((a : ℝ) / q))‖ ^ 2)
  simp only [ReviewLargeSieve.fpt]
  rw [hs]
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
  rw [shift, norm_mul, norm_e, one_mul]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [ee_eq]

/-- The arithmetic large sieve with numerator `N + 5 Q² (log₂ Q + 2)`. -/
theorem arith_large_sieve' (A : Finset ℤ) (M : ℤ) {N Q : ℕ} (hA : ∀ n ∈ A, M < n ∧ n ≤ M + N)
    (hQ : 1 ≤ Q) (ω : ℕ → ℕ)
    (hω : ∀ p : ℕ, p.Prime → p ≤ Q →
      ω p < p ∧ (A.image fun n => n % (p : ℤ)).card ≤ p - ω p) :
    (A.card : ℝ) * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q ≤
      (N : ℝ) + 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 2) := by
  set c : ℤ → ℂ := fun _ => 1
  have T0 : ‖T A c 0‖ ^ 2 = (A.card : ℝ) ^ 2 := by simp [T, c]
  have each : ∀ q ∈ (Icc 1 Q).filter Squarefree,
      hfac ω q * (A.card : ℝ) ^ 2 ≤
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q)‖ ^ 2 := by
    intro q hq
    obtain ⟨hq1, sq⟩ := mem_filter.mp hq
    have hyp : ∀ p ∈ q.primeFactors, ω p < p ∧ (A.image fun n => n % (p : ℤ)).card ≤ p - ω p := by
      intro p hp
      have := Nat.mem_primeFactors.mp hp
      exact hω p this.1 ((Nat.le_of_dvd (by have := (mem_Icc.mp hq1).1; omega) this.2.1).trans
        (mem_Icc.mp hq1).2)
    have := montgomery A c ω q sq hyp 0
    rw [T0] at this
    simpa using this
  have bridge := additive_bridge' A M hA hQ c
  have mass : ∑ n ∈ A, ‖c n‖ ^ 2 = (A.card : ℝ) := by simp [c]
  rw [mass] at bridge
  set R : ℝ := (N : ℝ) + 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 2)
  have total : (A.card : ℝ) ^ 2 * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q ≤ R * (A.card : ℝ) := by
    calc (A.card : ℝ) ^ 2 * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q
        = ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q * (A.card : ℝ) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
      _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q)‖ ^ 2 :=
          sum_le_sum each
      _ ≤ ∑ q ∈ Icc 1 Q,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
      _ ≤ _ := bridge
  have R0 : 0 ≤ R := by positivity
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; simp; exact R0
  · have cpos : (0 : ℝ) < A.card := by exact_mod_cast hpos
    have : (A.card : ℝ) * ((A.card : ℝ) * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q) ≤
        (A.card : ℝ) * R := by nlinarith [total]
    exact le_of_mul_le_mul_left this cpos

end

end Young.Sieve2
