import Young.Smooth
import Mathlib.Data.Nat.Digits.Lemmas

namespace Young

/-- Number of ones in the binary expansion. -/
def onesCount (x : ℕ) : ℕ := (Nat.digits 2 x).count 1

lemma onesCount_two_mul (x : ℕ) : onesCount (2 * x) = onesCount x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · unfold onesCount
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : 2 * x % 2 = 0 := by omega
    have h2 : 2 * x / 2 = x := by omega
    rw [h1, h2]
    simp

lemma onesCount_two_mul_add_one (x : ℕ) :
    onesCount (2 * x + 1) = onesCount x + 1 := by
  unfold onesCount
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * x + 1) % 2 = 1 := by omega
  have h2 : (2 * x + 1) / 2 = x := by omega
  rw [h1, h2]
  simp

lemma onesCount_two_pow_mul (k x : ℕ) : onesCount (2 ^ k * x) = onesCount x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, onesCount_two_mul, ih]

lemma onesCount_64_mul (x : ℕ) : onesCount (64 * x) = onesCount x := by
  have := onesCount_two_pow_mul 6 x
  norm_num at this
  exact this

lemma onesCount_64_mul_add_two_pow (x k : ℕ) (hk : k < 6) :
    onesCount (64 * x + 2 ^ k) = onesCount x + 1 := by
  have h64 : (64 : ℕ) = 2 ^ k * 2 * 2 ^ (5 - k) := by
    rw [← pow_succ, ← pow_add]
    have : k + 1 + (5 - k) = 6 := by omega
    rw [this]; norm_num
  have : 64 * x + 2 ^ k = 2 ^ k * (2 * (2 ^ (5 - k) * x) + 1) := by
    rw [h64]; ring
  rw [this, onesCount_two_pow_mul, onesCount_two_mul_add_one,
    onesCount_two_pow_mul]

/-- The odd window values. -/
def oddWindows : Finset ℕ := (Finset.Ico 1 64).filter Odd

/-- Binary window decomposition: every `n < 2 ^ (6 * m)` is a sum
`∑ d * f d` over odd `d < 64` with at most `m` ones in total among the
binary expansions of the `f d`. -/
theorem window_decomposition (m n : ℕ) (hn : n < 2 ^ (6 * m)) :
    ∃ f : ℕ → ℕ, n = ∑ d ∈ oddWindows, d * f d ∧
      ∑ d ∈ oddWindows, (Nat.digits 2 (f d)).count 1 ≤ m := by
  induction m generalizing n with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp at hn; simp [hn]
    · simp
  | succ m ih =>
    have hq : n / 64 < 2 ^ (6 * m) := by
      rw [show 6 * (m + 1) = 6 * m + 6 by ring, pow_add] at hn
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa using hn
    obtain ⟨g, hg, hgc⟩ := ih (n / 64) hq
    have hdiv : n = 64 * (n / 64) + n % 64 := (Nat.div_add_mod n 64).symm
    have hr : n % 64 < 64 := Nat.mod_lt _ (by norm_num)
    by_cases h0 : n % 64 = 0
    · refine ⟨fun d => 64 * g d, ?_, ?_⟩
      · rw [hdiv, h0, hg, Finset.mul_sum]
        simp only [add_zero]
        refine Finset.sum_congr rfl fun d _ => by ring
      · have : ∀ d, (Nat.digits 2 (64 * g d)).count 1 =
            (Nat.digits 2 (g d)).count 1 := fun d => onesCount_64_mul (g d)
        simp only [this]
        omega
    · obtain ⟨k, o, ho, hko⟩ := Nat.exists_eq_two_pow_mul_odd h0
      have hkpos : 0 < 2 ^ k := by positivity
      have hopos : 0 < o := ho.pos
      have hole : o ≤ n % 64 := by
        rw [hko]; exact Nat.le_mul_of_pos_left o hkpos
      have hk : k < 6 := by
        by_contra hk
        have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ k ≤ n % 64 := by
          rw [hko]; exact Nat.le_mul_of_pos_right _ hopos
        have h3 : (2 : ℕ) ^ 6 = 64 := by norm_num
        omega
      have hoS : o ∈ oddWindows := by
        simp only [oddWindows, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hopos, by omega⟩, ho⟩
      refine ⟨fun d => 64 * g d + if d = o then 2 ^ k else 0, ?_, ?_⟩
      · simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', hoS, if_true]
        have hs : ∑ d ∈ oddWindows, d * (64 * g d) = 64 * (n / 64) := by
          rw [hg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
        rw [hs]
        have : o * 2 ^ k = n % 64 := by rw [hko, mul_comm]
        omega
      · have : ∀ d, (Nat.digits 2 (64 * g d + if d = o then 2 ^ k else 0)).count 1
            = (Nat.digits 2 (g d)).count 1 + if d = o then 1 else 0 := by
          intro d
          split_ifs
          · exact onesCount_64_mul_add_two_pow (g d) k hk
          · exact onesCount_64_mul (g d)
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', hoS, if_true]
        omega

/-- The same statement with the window set written out. -/
theorem window_decomposition' (m n : ℕ) (hn : n < 2 ^ (6 * m)) :
    ∃ f : ℕ → ℕ, n = ∑ d ∈ (Finset.Ico 1 64).filter Odd, d * f d ∧
      ∑ d ∈ (Finset.Ico 1 64).filter Odd, (Nat.digits 2 (f d)).count 1 ≤ m :=
  window_decomposition m n hn

end Young
