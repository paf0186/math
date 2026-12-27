/- Source: claude-six-products and codex-young-two, Young/Two/Levels.lean. -/
import Young.Two.Bridge
import Young.Two.GolayTop

/-! Cover a bit range by equal intervals with integral anchors for the cubic setup. -/

open Finset
open Young.Explicit.GolayLevels
open scoped Classical

set_option exponentiation.threshold 2000
set_option maxRecDepth 6000

namespace Young.Filler

def WindowBound (G : ℕ → Prop) (Bp s : ℕ) : Prop :=
  ∀ n : ℕ, s ≤ n.log2 + 1 → n.log2 + 1 ≤ s + 1 → 2 ^ (s - 1) ≤ N 3 n → N 3 n < 2 ^ s →
    ∀ M : Finset ℕ, (∀ m ∈ M, N 3 n ≤ m ∧ (m : ℝ) ≤ 1.05 * N 3 n ∧ ¬ TwoGood G Bp s m) →
      (M.card : ℝ) * (s : ℝ) ^ 11 * 32 ≤ N 3 n

theorem cover_two {G : ℕ → Prop} {Bp s : ℕ} (hs : 3900 < s) (hw : WindowBound G Bp s) :
    ((Ico (2 ^ (s - 1)) (2 ^ s)).filter fun m => ¬ TwoGood G Bp s m).card * s ^ 11 ≤ 2 ^ s := by
  set D : ℕ := 2 ^ (s - 7)
  have hd : 0 < D := by positivity
  have ha : 2 ^ (s - 1) = 64 * D := by
    rw [show 64 = (2 : ℕ) ^ 6 by norm_num, ← pow_add]; congr 1; omega
  have hb : 2 ^ s = 128 * D := by
    rw [show 128 = (2 : ℕ) ^ 7 by norm_num, ← pow_add]; congr 1; omega
  let E := (Ico (2 ^ (s - 1)) (2 ^ s)).filter fun m => ¬ TwoGood G Bp s m
  let M := fun i : ℕ => E.filter fun m => m / (2 * D) = 32 + i
  have hcover : E ⊆ (range 32).biUnion M := by
    intro m hm
    have h := (mem_filter.mp hm).1
    rw [mem_Ico, ha, hb] at h
    have hlo : 32 ≤ m / (2 * D) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hhi : m / (2 * D) < 64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    exact mem_biUnion.mpr ⟨m / (2 * D) - 32, mem_range.mpr (by omega), mem_filter.mpr ⟨hm, by omega⟩⟩
  have hm : ∀ i ∈ range 32, (M i).card * s ^ 11 * 32 ≤ 2 ^ s := by
    intro i hi
    rw [mem_range] at hi
    set A := (32 + i) * D
    set n := 3 * A
    have ha1 : 32 * D ≤ A := Nat.mul_le_mul_right _ (by omega)
    have ha2 : A < 64 * D := Nat.mul_lt_mul_of_pos_right (by omega) hd
    have hn : 0 < n := by omega
    have hn1 : s ≤ n.log2 + 1 := by
      have h := (Nat.le_log2 hn.ne').mpr (show 2 ^ (s - 1) ≤ n by rw [ha]; omega)
      omega
    have hn2 : n.log2 + 1 ≤ s + 1 := by
      have h := (Nat.log2_lt hn.ne').mpr (show n < 2 ^ (s + 1) by rw [pow_succ, hb]; omega)
      omega
    have he : N 3 n = ((2 * A : ℕ) : ℝ) := by unfold N n; push_cast; ring
    have hlo : (2 : ℝ) ^ (s - 1) ≤ N 3 n := by
      rw [he]; exact_mod_cast (show 2 ^ (s - 1) ≤ 2 * A by rw [ha]; omega)
    have hhi : N 3 n < (2 : ℝ) ^ s := by
      rw [he]; exact_mod_cast (show 2 * A < 2 ^ s by rw [hb]; omega)
    have hh : ∀ m ∈ M i, N 3 n ≤ m ∧ (m : ℝ) ≤ 1.05 * N 3 n ∧ ¬ TwoGood G Bp s m := by
      intro m hmem
      obtain ⟨hE,hdv⟩ := mem_filter.mp hmem
      have hl : 2 * A ≤ m := by
        rw [show 2 * A = (32+i) * (2*D) by unfold A; ring]
        exact (Nat.le_div_iff_mul_le (by positivity)).mp hdv.ge
      have hu : m < 2 * A + 2 * D := by
        rw [show 2 * A + 2 * D = (32+i+1) * (2*D) by unfold A; ring]
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
      rw [he]
      refine ⟨by exact_mod_cast hl, ?_, (mem_filter.mp hE).2⟩
      have h21 : 20 * m ≤ 21 * (2 * A) := by omega
      have h21' : (20 : ℝ) * m ≤ 21 * ((2 * A : ℕ) : ℝ) := by exact_mod_cast h21
      linarith
    exact_mod_cast (hw n hn1 hn2 hlo hhi (M i) hh).trans hhi.le
  have hc := (card_le_card hcover).trans card_biUnion_le
  apply le_of_mul_le_mul_right _ (by decide : 0 < 32)
  calc
    _ ≤ (∑ i ∈ range 32, (M i).card) * s ^ 11 * 32 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = ∑ i ∈ range 32, (M i).card * s ^ 11 * 32 := by rw [sum_mul, sum_mul]
    _ ≤ ∑ _i ∈ range 32, 2 ^ s := sum_le_sum hm
    _ = _ := by simp [Nat.mul_comm]

theorem two_products_of_size {Bp Bc : ℕ}
    (hsize : ∀ n : ℕ, 3900 < n.log2 + 1 → n.log2 + 1 ≤ Bc + 1 → 2 * r 3 n + 4 ≤ Bp) :
    TwoProducts Bp Bc := by
  intro G few _ s hs hc
  apply cover_two hs
  intro n hn hn' _ _ M hM
  have big := lt_of_lt_of_le hs hn
  obtain ⟨σ,h3,hm,hf,hl,he⟩ := two_setup G few n big (hsize n big (by omega))
  subst n
  rw [← h3] at hM ⊢
  exact σ.count_good_window hs hn hn' hf hl he M hM

theorem two_products_pow {Bp E : ℕ} (hs : 128 * (E + 1) + 6 ≤ Bp) :
    TwoProducts Bp (2 ^ E) := by
  refine two_products_of_size fun n big hbc => (r_size (E := E + 1) big ?_).trans hs
  rw [pow_succ]
  have : 1 ≤ (2 : ℕ) ^ E := Nat.one_le_two_pow
  omega

set_option exponentiation.threshold 32000 in
/-- Level 3 of two.tex with the Golay bit limits. -/
theorem twoProducts_cap : TwoProducts (2 ^ 32000) Explicit.Balanced.cap := by
  unfold Explicit.Balanced.cap
  apply two_products_pow
  rw [Explicit.Balanced.topIndex_eq, show (2 : ℕ) ^ 32000 = 2 ^ 10 * 2 ^ 31990 by rw [← pow_add]]
  have bound (y : ℕ) (hy : 1 ≤ y) : 128 * (y + 1) + 6 ≤ 2 ^ 10 * y := by omega
  exact bound _ Nat.one_le_two_pow

/-- Level 2 uses the same distribution. -/
theorem twoProducts_middle : TwoProducts (2 ^ 22) (2 ^ 32000) :=
  two_products_pow (by norm_num)

end Young.Filler
