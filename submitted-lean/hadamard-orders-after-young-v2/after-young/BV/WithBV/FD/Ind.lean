/- Source: claude-review-four, Young/FD/Ind.lean. -/
import WithBV.FD.SiegelPiece
import WithBV.Review.Lemma1.EulerProd

/-!
# The weights as interval times class times base weight

`Wl u Y n = 1_I(n) 1[8 | n-1] u(n)` with `I = (⌈7Y⌉-2, 7.01Y-1]`,
`Wv u Y n = 1_I(n) 1[8 | n-1] u(n)` with `I = (⌈10Y⌉-2, 10.4Y-1]`,
`Wd u Y n = 1_I(n) 1[2 | n-1] u(n)` with `I = (3Y, 5Y]`. Also the bound
`C_z <= e (1 + log z)^3` (claude-lean-analytic's Euler product bound).
-/

open Finset Real

namespace Young.FD
open Young.Review Young.FM Review.Lemma1
open scoped Classical

/-- `1[X' < n <= X' + H] 1[m | n - 1]` as a complex number. -/
noncomputable def iota (X' H : ℝ) (m : ℕ) (n : ℤ) : ℂ :=
  Review.Lemma1.ind X' H n * (if (m : ℤ) ∣ n - 1 then 1 else 0)

theorem Wl_iota (u : ℕ → ℝ) {Y : ℝ} (hY : 10 ≤ Y) (n : ℤ) :
    Wl u Y n = iota ((⌈7 * Y⌉ : ℝ) - 2) (7.01 * Y - 1 - ((⌈7 * Y⌉ : ℝ) - 2)) 8 n * (u n.toNat : ℂ) := by
  unfold Wl iota Review.Lemma1.ind
  have c1 := Int.le_ceil (7 * Y)
  have c2 := Int.ceil_lt_add_one (7 * Y)
  have key : (0 ≤ n ∧ (n + 1).toNat ∈ Ls8 Y) ↔
      (((⌈7 * Y⌉ : ℝ) - 2 < n ∧ (n:ℝ) ≤ (⌈7 * Y⌉ : ℝ) - 2 + (7.01 * Y - 1 - ((⌈7 * Y⌉ : ℝ) - 2))) ∧
        ((8:ℕ):ℤ) ∣ n - 1) := by
    simp only [Ls8, Ls, mem_filter, mem_range]
    constructor
    · rintro ⟨h0, ⟨⟨-, a1, a2, -⟩, a4⟩⟩
      have e : (((n + 1).toNat : ℕ) : ℝ) = n + 1 := by
        have : (((n + 1).toNat : ℕ) : ℤ) = n + 1 := by omega
        exact_mod_cast this
      rw [e] at a1 a2
      have hc : ⌈7 * Y⌉ ≤ n + 1 := Int.ceil_le.mpr (by push_cast; linarith)
      have hc' : ((⌈7 * Y⌉ : ℤ) : ℝ) ≤ n + 1 := by exact_mod_cast hc
      refine ⟨⟨by linarith, by linarith⟩, by push_cast; omega⟩
    · rintro ⟨⟨a1, a2⟩, a3⟩
      push_cast at a3
      have hn : ⌈7 * Y⌉ - 2 < n := by exact_mod_cast a1
      have n1 : (7 * Y : ℝ) ≤ n + 1 := by
        have : ((⌈7 * Y⌉ : ℤ) : ℝ) ≤ n + 1 := by exact_mod_cast (show ⌈7 * Y⌉ ≤ n + 1 by omega)
        linarith
      have n0 : 0 ≤ n := by
        have : (0:ℝ) ≤ n := by linarith
        exact_mod_cast this
      have e : (((n + 1).toNat : ℕ) : ℝ) = n + 1 := by
        have : (((n + 1).toNat : ℕ) : ℤ) = n + 1 := by omega
        exact_mod_cast this
      have b2 : (((n + 1).toNat : ℕ) : ℝ) ≤ 7.01 * Y := by rw [e]; linarith
      have b1 : 7 * Y ≤ (((n + 1).toNat : ℕ) : ℝ) := by rw [e]; exact n1
      have b0 : (n + 1).toNat < ⌊8 * Y⌋₊ + 1 := Nat.lt_succ_of_le (Nat.le_floor (by linarith))
      exact ⟨n0, ⟨⟨b0, b1, b2, by omega⟩, by omega⟩⟩
  by_cases h : 0 ≤ n ∧ (n + 1).toNat ∈ Ls8 Y
  · obtain ⟨hi, hd⟩ := key.mp h
    rw [if_pos h, if_pos hi, if_pos hd]; ring
  · rw [if_neg h]
    by_cases hi : (⌈7 * Y⌉ : ℝ) - 2 < n ∧ (n:ℝ) ≤ (⌈7 * Y⌉ : ℝ) - 2 + (7.01 * Y - 1 - ((⌈7 * Y⌉ : ℝ) - 2))
    · rw [if_pos hi, if_neg (fun hd => h (key.mpr ⟨hi, hd⟩))]; ring
    · rw [if_neg hi]; ring

theorem Wv_iota (u : ℕ → ℝ) {Y : ℝ} (hY : 10 ≤ Y) (n : ℤ) :
    Wv u Y n = iota ((⌈10 * Y⌉ : ℝ) - 2) (10.4 * Y - 1 - ((⌈10 * Y⌉ : ℝ) - 2)) 8 n * (u n.toNat : ℂ) := by
  unfold Wv iota Review.Lemma1.ind
  have c1 := Int.le_ceil (10 * Y)
  have c2 := Int.ceil_lt_add_one (10 * Y)
  have key : (0 ≤ n ∧ Odd n ∧ ((n + 1) / 2).toNat ∈ Vs4 Y) ↔
      (((⌈10 * Y⌉ : ℝ) - 2 < n ∧ (n:ℝ) ≤ (⌈10 * Y⌉ : ℝ) - 2 + (10.4 * Y - 1 - ((⌈10 * Y⌉ : ℝ) - 2))) ∧
        ((8:ℕ):ℤ) ∣ n - 1) := by
    simp only [Vs4, Vs, mem_filter, mem_range]
    constructor
    · rintro ⟨h0, ho, ⟨⟨-, a1, a2, -⟩, a4⟩⟩
      obtain ⟨k, hk⟩ := ho
      have e : ((((n + 1) / 2).toNat : ℕ) : ℝ) = (n + 1) / 2 := by
        have : ((((n + 1) / 2).toNat : ℕ) : ℤ) = k + 1 := by omega
        rw [show ((n:ℝ) + 1) / 2 = ((k + 1 : ℤ) : ℝ) by rw [hk]; push_cast; ring]
        exact_mod_cast this
      rw [e] at a1 a2
      have hc : ⌈10 * Y⌉ ≤ n + 1 := Int.ceil_le.mpr (by push_cast; linarith)
      have hc' : ((⌈10 * Y⌉ : ℤ) : ℝ) ≤ n + 1 := by exact_mod_cast hc
      refine ⟨⟨by linarith, by linarith⟩, by push_cast; omega⟩
    · rintro ⟨⟨a1, a2⟩, a3⟩
      push_cast at a3
      have hn : ⌈10 * Y⌉ - 2 < n := by exact_mod_cast a1
      have n1 : (10 * Y : ℝ) ≤ n + 1 := by
        have : ((⌈10 * Y⌉ : ℤ) : ℝ) ≤ n + 1 := by exact_mod_cast (show ⌈10 * Y⌉ ≤ n + 1 by omega)
        linarith
      have n0 : 0 ≤ n := by
        have : (0:ℝ) ≤ n := by linarith
        exact_mod_cast this
      have ho : Odd n := ⟨(n - 1) / 2, by omega⟩
      have e : ((((n + 1) / 2).toNat : ℕ) : ℝ) = (n + 1) / 2 := by
        have h2 : ((((n + 1) / 2).toNat : ℕ) : ℤ) = (n + 1) / 2 := by omega
        have h3 : (((n + 1) / 2 : ℤ) : ℝ) = ((n:ℝ) + 1) / 2 := by
          rw [Int.cast_div (by omega) (by norm_num)]; push_cast; ring
        rw [← h3]; exact_mod_cast h2
      have b2 : ((((n + 1) / 2).toNat : ℕ) : ℝ) ≤ 5.2 * Y := by rw [e]; linarith
      have b1 : 5 * Y ≤ ((((n + 1) / 2).toNat : ℕ) : ℝ) := by rw [e]; linarith
      have b0 : ((n + 1) / 2).toNat < ⌊6 * Y⌋₊ + 1 := Nat.lt_succ_of_le (Nat.le_floor (by linarith))
      exact ⟨n0, ho, ⟨⟨b0, b1, b2, by omega⟩, by omega⟩⟩
  by_cases h : 0 ≤ n ∧ Odd n ∧ ((n + 1) / 2).toNat ∈ Vs4 Y
  · obtain ⟨hi, hd⟩ := key.mp h
    rw [if_pos h, if_pos hi, if_pos hd]; ring
  · rw [if_neg h]
    by_cases hi : (⌈10 * Y⌉ : ℝ) - 2 < n ∧
        (n:ℝ) ≤ (⌈10 * Y⌉ : ℝ) - 2 + (10.4 * Y - 1 - ((⌈10 * Y⌉ : ℝ) - 2))
    · rw [if_pos hi, if_neg (fun hd => h (key.mpr ⟨hi, hd⟩))]; ring
    · rw [if_neg hi]; ring

theorem Wd_iota (u : ℕ → ℝ) {Y : ℝ} (hY : 10 ≤ Y) (n : ℤ) :
    Wd u Y n = iota (3 * Y) (2 * Y) 2 n * (u n.toNat : ℂ) := by
  unfold Wd iota Review.Lemma1.ind
  have key : (0 ≤ n ∧ Odd n ∧ 3 * Y < n ∧ (n:ℝ) ≤ 5 * Y) ↔
      ((3 * Y < n ∧ (n:ℝ) ≤ 3 * Y + 2 * Y) ∧ ((2:ℕ):ℤ) ∣ n - 1) := by
    constructor
    · rintro ⟨-, ⟨k, hk⟩, a1, a2⟩
      exact ⟨⟨a1, by linarith⟩, ⟨k, by push_cast; omega⟩⟩
    · rintro ⟨⟨a1, a2⟩, ⟨k, hk⟩⟩
      have n0 : 0 ≤ n := by
        have : (0:ℝ) ≤ n := by linarith
        exact_mod_cast this
      exact ⟨n0, ⟨k, by push_cast at hk; omega⟩, a1, by linarith⟩
  by_cases h : 0 ≤ n ∧ Odd n ∧ 3 * Y < n ∧ (n:ℝ) ≤ 5 * Y
  · obtain ⟨hi, hd⟩ := key.mp h
    rw [if_pos h, if_pos hi, if_pos hd]; ring
  · rw [if_neg h]
    by_cases hi : 3 * Y < n ∧ (n:ℝ) ≤ 3 * Y + 2 * Y
    · rw [if_pos hi, if_neg (fun hd => h (key.mpr ⟨hi, hd⟩))]; ring
    · rw [if_neg hi]; ring

theorem Cz_le_euler {z : ℝ} (hz : 3 ≤ z) (m : ℕ) : Cz z m ≤ exp 1 * (1 + log z) ^ 3 := by
  have h3 : 3 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have h3r : (3:ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast h3
  have e := Review.Lemma1.EP.euler_prod_le h3
  have hfl : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
  have l1 : log (⌊z⌋₊ : ℝ) ≤ log z := log_le_log (by linarith) hfl
  have l0 : (0:ℝ) ≤ log (⌊z⌋₊ : ℝ) := log_nonneg (by linarith)
  refine le_trans ?_ (e.trans ?_)
  · unfold Cz Review.Lemma1.EP.primesTo
    apply Finset.prod_le_prod₀
    · intro l hl; split_ifs
      · exact le_refl 0
      · exact factor_nonneg (mem_filter.mp hl).2
    · intro l hl; split_ifs
      · exact factor_nonneg (mem_filter.mp hl).2
      · exact le_refl _
  · have : 0 ≤ 1 + log (⌊z⌋₊ : ℝ) := by linarith
    gcongr

end Young.FD
