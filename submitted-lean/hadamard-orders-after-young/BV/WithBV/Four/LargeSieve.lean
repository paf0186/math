/- Source: claude-review-four, Young/Review/LargeSieve.lean. -/
import WithBV.Four.LogSum
import WithBV.Four.MertensLite

/-!
# The arithmetic large sieve (stated) and its denominator

`ArithLargeSieve` is Montgomery's arithmetic large sieve (1968; Tao, 254A
Notes 4, Thm 45), with `N + Q^2` in place of the sharper `N - 1 + Q^2`.
`J_lower`: the truncated denominator with four classes per prime is at
least the full Euler product times `1 - (sum 4 log p / p)/log Q`.
-/

open Finset Real
namespace Young.Review.LS

/-- Montgomery's arithmetic large sieve: a set of integers in an interval of
length `N` avoiding `|E p|` classes modulo each `p ∈ P` (primes `≤ Q`). -/
def ArithLargeSieve : Prop :=
  ∀ (N Q : ℕ) (P : Finset ℕ) (E : ℕ → Finset ℕ) (S : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≤ Q ∧ (∀ e ∈ E p, e < p) ∧ (E p).card < p) →
    (∀ n ∈ S, n < N ∧ ∀ p ∈ P, n % p ∉ E p) →
    (S.card : ℝ) * (∑ T ∈ P.powerset.filter (fun T => ∏ p ∈ T, p ≤ Q),
        ∏ p ∈ T, ((E p).card : ℝ) / ((p:ℝ) - (E p).card)) ≤ N + Q^2

/-- The four-form estimate can absorb a fixed factor in the numerator. -/
def ArithLargeSieveWith (K : ℝ) : Prop :=
  ∀ (N Q : ℕ) (P : Finset ℕ) (E : ℕ → Finset ℕ) (S : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≤ Q ∧ (∀ e ∈ E p, e < p) ∧ (E p).card < p) →
    (∀ n ∈ S, n < N ∧ ∀ p ∈ P, n % p ∉ E p) →
    (S.card : ℝ) * (∑ T ∈ P.powerset.filter (fun T => ∏ p ∈ T, p ≤ Q),
        ∏ p ∈ T, ((E p).card : ℝ) / ((p:ℝ) - (E p).card)) ≤ K * (N + Q^2)

theorem with_one (ls : ArithLargeSieve) : ArithLargeSieveWith 1 := by
  intro N Q P E S hP hS
  rw [one_mul]
  exact ls N Q P E S hP hS

noncomputable def g4 (p : ℕ) : ℝ := 4 / ((p:ℝ) - 4)

theorem sum_containing (P : Finset ℕ) (f : ℕ → ℝ) {p : ℕ} (hp : p ∈ P) :
    ∑ T ∈ P.powerset, (if p ∈ T then ∏ q ∈ T, f q else 0) =
      f p * ∏ q ∈ P.erase p, (1 + f q) := by
  have hP : P = insert p (P.erase p) := (insert_erase hp).symm
  rw [hP, sum_powerset_insert (notMem_erase p P)]
  have z : ∑ t ∈ (P.erase p).powerset, (if p ∈ t then ∏ q ∈ t, f q else 0) = 0 :=
    sum_eq_zero fun t ht => by
      rw [if_neg (fun h => notMem_erase p P (mem_powerset.mp ht h))]
  rw [z, zero_add, erase_insert (notMem_erase p P), prod_one_add, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have pt : p ∉ t := fun h => notMem_erase p P (mem_powerset.mp ht h)
  rw [if_pos (mem_insert_self p t), prod_insert pt]

theorem J_lower (P : Finset ℕ) (Q : ℕ) (hQ : 2 ≤ Q) (hP : ∀ p ∈ P, 5 ≤ p) :
    (∏ p ∈ P, (1 + g4 p)) * (1 - (∑ p ∈ P, 4 * log p / p) / log Q) ≤
      ∑ T ∈ P.powerset.filter (fun T => ∏ p ∈ T, p ≤ Q), ∏ p ∈ T, g4 p := by
  have g0 : ∀ p ∈ P, 0 < g4 p := fun p hp => by
    unfold g4; have : (5:ℝ) ≤ p := by exact_mod_cast hP p hp
    exact div_pos (by norm_num) (by linarith)
  have lQ : 0 < log (Q:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < Q))
  set F := ∏ p ∈ P, (1 + g4 p)
  have full : ∑ T ∈ P.powerset, ∏ p ∈ T, g4 p = F := (prod_one_add P).symm
  have tnn : ∀ T ∈ P.powerset, 0 ≤ ∏ p ∈ T, g4 p := fun T hT =>
    prod_nonneg fun p hp => (g0 p (mem_powerset.mp hT hp)).le
  -- the weighted log sum
  have wlog : ∑ T ∈ P.powerset, (∏ p ∈ T, g4 p) * log (∏ p ∈ T, (p:ℝ)) =
      F * ∑ p ∈ P, 4 * log p / p := by
    have e1 : ∀ T ∈ P.powerset, (∏ p ∈ T, g4 p) * log (∏ p ∈ T, (p:ℝ)) =
        ∑ p ∈ P, log p * (if p ∈ T then ∏ q ∈ T, g4 q else 0) := by
      intro T hT
      rw [log_prod (fun p hp => by
        have := hP p (mem_powerset.mp hT hp); positivity), mul_sum]
      rw [← sum_filter_add_sum_filter_not P (· ∈ T)]
      have z : ∑ p ∈ P.filter (· ∉ T), log (p:ℝ) * (if p ∈ T then ∏ q ∈ T, g4 q else 0) = 0 :=
        sum_eq_zero fun p hp => by rw [if_neg (mem_filter.mp hp).2, mul_zero]
      rw [z, add_zero]
      have e : P.filter (· ∈ T) = T := by
        ext p; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨mem_powerset.mp hT h, h⟩⟩
      rw [e]
      exact sum_congr rfl fun p hp => by rw [if_pos hp]; ring
    rw [sum_congr rfl e1, sum_comm, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← mul_sum, sum_containing P g4 hp]
    have p5 : (5:ℝ) ≤ p := by exact_mod_cast hP p hp
    have hF : F = (1 + g4 p) * ∏ q ∈ P.erase p, (1 + g4 q) := (mul_prod_erase P _ hp).symm
    rw [hF]
    set R := ∏ q ∈ P.erase p, (1 + g4 q)
    have hg : g4 p = 4/((p:ℝ)-4) := rfl
    have hp4 : (p:ℝ) - 4 ≠ 0 := by linarith
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    rw [hg]
    field_simp
    ring
  -- Markov on the tail
  have tail : ∑ T ∈ P.powerset.filter (fun T => ¬ ∏ p ∈ T, p ≤ Q), ∏ p ∈ T, g4 p ≤
      (F * ∑ p ∈ P, 4 * log p / p) / log Q := by
    rw [le_div_iff₀ lQ, ← wlog, sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun T => ¬ ∏ p ∈ T, p ≤ Q) P.powerset) fun T hT _ =>
      mul_nonneg (tnn T hT) (log_nonneg (by
        have : (1:ℝ) ≤ ∏ p ∈ T, (p:ℝ) := by
          rw [← Nat.cast_prod]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr
            (prod_ne_zero_iff.mpr fun p hp => by
              have := hP p (mem_powerset.mp hT hp); omega)
        exact this)))
    refine sum_le_sum fun T hT => ?_
    obtain ⟨hT1, hT2⟩ := mem_filter.mp hT
    apply mul_le_mul_of_nonneg_left _ (tnn T hT1)
    have : (Q:ℝ) < ∏ p ∈ T, (p:ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast not_le.mp hT2
    exact log_le_log (by positivity) this.le
  have split := sum_filter_add_sum_filter_not P.powerset (fun T => ∏ p ∈ T, p ≤ Q)
    (fun T => ∏ p ∈ T, g4 p)
  rw [full] at split
  rw [mul_sub, mul_one, mul_div_assoc']
  linarith

end Young.Review.LS
