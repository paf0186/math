/- Source: claude-review-four, Young/Review/CMConv.lean. -/
import WithBV.Four.CMMainT

/-!
# The two sums of the main term in the form of `SP_asymp` and `SL_asymp`
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem zmod_cast_iff (N r n : ℕ) : (r : ZMod N) = (n : ZMod N) ↔ n % N = r % N := by
  rw [ZMod.natCast_eq_natCast_iff']; exact eq_comm

theorem sumP_conv (X : ℝ) (T : Finset ℕ) (c3 : (l : T) → ZMod l) (N rp : ℕ)
    (hrp : ∀ n : ℕ, n % N = rp % N ↔ (n % 8 = 5 ∧ ∀ l : T, (n : ZMod l) = c3 l)) :
    ∑ p ∈ Pset X T c3, lam p * ((p:ℝ) + 1/2) =
      ∑ n ∈ Icc ⌈X⌉₊ ⌊1.01 * X⌋₊, δp N (rp : ZMod N) n * ((n:ℝ) + 1/2) := by
  unfold Pset
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  have hc := (zmod_cast_iff N rp n).trans (hrp n)
  unfold δp lam
  by_cases h1 : n % 8 = 5 ∧ ∀ l : T, (n : ZMod l) = c3 l
  · by_cases h2 : n.Prime
    · rw [if_pos h1, if_pos h2, if_pos ⟨hc.mpr h1, h2⟩]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), zero_mul]
  · rw [if_neg h1, if_neg (fun h => h1 (hc.mp h.1)), zero_mul]

theorem sumL_conv {X : ℝ} (hY : 1000 ≤ Yof X) (T : Finset ℕ) (c1 : (l : T) → ZMod l) (N rm : ℕ)
    (hrm : ∀ n : ℕ, n % N = rm % N ↔ (n % 8 = 1 ∧ ∀ l : T, (n : ZMod l) = c1 l - 1))
    (a : ℕ → ℝ) (ha : ∀ L, a L = if (L ∈ Ls8 (Yof X) ∧ ∀ l : T, (L : ZMod l) = c1 l)
      then lam (L-1) else 0) :
    ∑ L ∈ range (⌊7.1 * Yof X⌋₊ + 1), a L / L =
      ∑ m ∈ Ioc (⌈7 * Yof X⌉₊ - 2) (⌊7.01 * Yof X⌋₊ - 1), δp N (rm : ZMod N) m * (1 / ((m:ℝ) + 1)) := by
  set Y := Yof X
  set lo := ⌈7 * Y⌉₊
  set hi := ⌊7.01 * Y⌋₊
  have l1 : 7 * Y ≤ lo := Nat.le_ceil _
  have l2 : (lo:ℝ) < 7 * Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have h1 : (hi:ℝ) ≤ 7.01 * Y := Nat.floor_le (by linarith)
  have h2 : 7.01 * Y < hi + 1 := Nat.lt_floor_add_one _
  have lo3 : 3 ≤ lo := by have : (3:ℝ) ≤ lo := by linarith
                          exact_mod_cast this
  have hi8 : hi ≤ ⌊8 * Y⌋₊ := Nat.floor_le_floor (by linarith)
  have memLs8 : ∀ L, L ∈ Ls8 Y ↔ (lo ≤ L ∧ L ≤ hi) ∧ L % 8 = 2 := by
    intro L
    simp only [Ls8, Ls, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨-, a1, a2, -⟩, a4⟩
      exact ⟨⟨Nat.ceil_le.mpr a1, Nat.le_floor a2⟩, a4⟩
    · rintro ⟨⟨a1, a2⟩, a4⟩
      exact ⟨⟨by omega, Nat.ceil_le.mp a1, (Nat.le_floor_iff (by linarith)).mp a2, by omega⟩, a4⟩
  -- restrict to `[lo, hi]`
  have step1 : ∑ L ∈ range (⌊7.1 * Y⌋₊ + 1), a L / L = ∑ L ∈ Icc lo hi, a L / L := by
    symm
    apply sum_subset
    · intro L hL
      have := (mem_Icc.mp hL).2
      exact mem_range.mpr (Nat.lt_succ_of_le (this.trans (Nat.floor_le_floor (by linarith))))
    · intro L _ hL
      rw [ha L, if_neg, zero_div]
      rintro ⟨hm, -⟩
      exact hL (mem_Icc.mpr ((memLs8 L).mp hm).1)
  -- shift `L = m + 1`
  have step2 : ∑ L ∈ Icc lo hi, a L / L = ∑ m ∈ Ioc (lo - 2) (hi - 1), a (m+1) / ((m+1 : ℕ) : ℝ) := by
    symm
    refine sum_nbij' (· + 1) (· - 1) (fun m hm => ?_) (fun L hL => ?_) (fun m _ => ?_)
      (fun L hL => ?_) (fun m _ => rfl)
    · simp only [mem_coe, mem_Ioc, mem_Icc] at hm ⊢; omega
    · simp only [mem_coe, mem_Ioc, mem_Icc] at hL ⊢; omega
    · simp
    · simp only [mem_coe, mem_Icc] at hL; omega
  rw [step1, step2]
  refine sum_congr rfl fun m hm => ?_
  have hm' := mem_Ioc.mp hm
  rw [ha (m+1), Nat.add_sub_cancel]
  have hc := (zmod_cast_iff N rm m).trans (hrm m)
  unfold δp lam
  have e1 : (m + 1 ∈ Ls8 Y) ↔ m % 8 = 1 := by
    rw [memLs8]; constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have e2 : (∀ l : T, ((m + 1 : ℕ) : ZMod l) = c1 l) ↔ (∀ l : T, (m : ZMod l) = c1 l - 1) := by
    refine forall_congr' fun l => ?_
    push_cast
    exact ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  have e3 : (m + 1 ∈ Ls8 Y ∧ ∀ l : T, ((m + 1 : ℕ) : ZMod l) = c1 l) ↔
      (m % 8 = 1 ∧ ∀ l : T, (m : ZMod l) = c1 l - 1) := and_congr e1 e2
  have cm : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
  by_cases h1 : m % 8 = 1 ∧ ∀ l : T, (m : ZMod l) = c1 l - 1
  · by_cases h2 : m.Prime
    · rw [if_pos (e3.mpr h1), if_pos h2, if_pos ⟨hc.mpr h1, h2⟩, cm]; ring
    · rw [if_pos (e3.mpr h1), if_neg h2, if_neg (fun h => h2 h.2), zero_div, zero_mul]
  · rw [if_neg (fun h => h1 (e3.mp h)), if_neg (fun h => h1 (hc.mp h.1)), zero_div, zero_mul]

end Young.Review
