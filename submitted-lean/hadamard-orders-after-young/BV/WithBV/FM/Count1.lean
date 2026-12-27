/- Source: claude-review-base, Young/FM/Count1.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import Mathlib.Data.Int.CardIntervalMod
import WithBV.FM.Bonf
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic

/-! One-dimensional counts in residue classes: an interval of integers meets
each class modulo `d` in `#S/d + O(1)` points, and a sum of a nonincreasing
weight over one class is `1/d` of the full sum up to the largest weight. -/

open Finset

namespace Young.FM.Count1

/-- A finite set of integers containing every integer between two of its
elements. -/
def OrdConvex (S : Finset ℤ) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S

lemma ordConvex_Icc (a b : ℤ) : OrdConvex (Icc a b) := by
  intro x hx y hy c h1 h2
  rw [mem_Icc] at *
  constructor <;> omega

lemma eq_Icc_of_ordConvex {S : Finset ℤ} (hS : OrdConvex S) (ne : S.Nonempty) :
    S = Icc (S.min' ne) (S.max' ne) := by
  ext c
  constructor
  · intro hc
    exact mem_Icc.mpr ⟨S.min'_le c hc, S.le_max' c hc⟩
  · intro hc
    rw [mem_Icc] at hc
    exact hS _ (S.min'_mem ne) _ (S.max'_mem ne) c hc.1 hc.2

lemma Ico_count (a n : ℤ) (hn : 0 ≤ n) (d : ℕ) (hd : 0 < d) (γ : ZMod d) :
    |((#((Ico a (a + n)).filter fun x : ℤ => (x : ZMod d) = γ) : ℕ) : ℝ) - n / d| ≤ 1 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  set v : ℤ := (γ.val : ℤ)
  have e : ∀ x : ℤ, (x : ZMod d) = γ ↔ x ≡ v [ZMOD d] := by
    intro x
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [v]
  have hc : #((Ico a (a + n)).filter fun x : ℤ => (x : ZMod d) = γ) = #{x ∈ Ico a (a + n) | x ≡ v [ZMOD d]} := by
    congr 1
    exact filter_congr fun x _ => e x
  rw [hc]
  have key := Int.Ico_filter_modEq_card a (a + n) (by exact_mod_cast hd : (0:ℤ) < d) v
  have uw : (((a + n : ℤ) : ℚ) - (v : ℚ)) / ((d : ℤ) : ℚ) - (((a : ℤ) : ℚ) - (v : ℚ)) / ((d : ℤ) : ℚ)
      = n / d := by
    have : ((d:ℤ):ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast; field_simp; ring
  have nn : (0:ℚ) ≤ n / d := by
    have : (0:ℚ) ≤ n := by exact_mod_cast hn
    positivity
  have bound : |((#{x ∈ Ico a (a + n) | x ≡ v [ZMOD d]} : ℕ) : ℚ) - n / d| ≤ 1 := by
    have kq : ((#{x ∈ Ico a (a + n) | x ≡ v [ZMOD d]} : ℕ) : ℚ) = ((max (⌈(((a + n : ℤ) : ℚ) - (v : ℚ)) / ((d : ℤ) : ℚ)⌉ -
        ⌈(((a : ℤ) : ℚ) - (v : ℚ)) / ((d : ℤ) : ℚ)⌉) 0 : ℤ) : ℚ) := by exact_mod_cast key
    rw [kq]
    generalize (((a + n : ℤ) : ℚ) - (v : ℚ)) / ((d : ℤ) : ℚ) = u at uw ⊢
    generalize (((a : ℤ) : ℚ) - (v : ℚ)) / ((d : ℤ) : ℚ) = w at uw ⊢
    have c1 := Int.le_ceil u
    have c2 := Int.ceil_lt_add_one u
    have c3 := Int.le_ceil w
    have c4 := Int.ceil_lt_add_one w
    have pos : (0:ℤ) ≤ ⌈u⌉ - ⌈w⌉ := by
      have : ((⌈u⌉ - ⌈w⌉ : ℤ) : ℚ) > -1 := by push_cast; linarith
      have : (⌈u⌉ - ⌈w⌉ : ℤ) > -1 := by exact_mod_cast this
      omega
    rw [max_eq_left pos, abs_le]; push_cast; constructor <;> linarith
  have : |((#{x ∈ Ico a (a + n) | x ≡ v [ZMOD d]} : ℕ) : ℝ) - (n : ℝ) / d| =
      ((|((#{x ∈ Ico a (a + n) | x ≡ v [ZMOD d]} : ℕ) : ℚ) - n / d| : ℚ) : ℝ) := by
    push_cast; rfl
  rw [this]
  exact_mod_cast bound

/-- An interval of integers meets each class modulo `d` in `#S/d ± 1` points. -/
theorem convex_count {S : Finset ℤ} (hS : OrdConvex S) (d : ℕ) (hd : 0 < d) (γ : ZMod d) :
    |((#(S.filter fun x : ℤ => (x : ZMod d) = γ) : ℕ) : ℝ) - (#S : ℝ) / d| ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  rw [eq_Icc_of_ordConvex hS ne]
  set a := S.min' ne
  set b := S.max' ne
  have ab : a ≤ b := S.min'_le _ (S.max'_mem ne)
  have e : Icc a b = Ico a (a + (b + 1 - a)) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e, Int.card_Ico, show a + (b + 1 - a) - a = b + 1 - a by ring]
  have := Ico_count a (b + 1 - a) (by omega) d hd γ
  rwa [show ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]]

/-- Summation of a nonincreasing nonnegative weight over a set of `t` with
counting function `t/d + O(1)`. -/
theorem abel_class (g : ℕ → ℝ) (hg : Antitone g) (n d : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ t, |((#{s ∈ range t | P s} : ℕ) : ℝ) - t / d| ≤ 1) (hg0 : ∀ t, 0 ≤ g t) :
    |∑ t ∈ range n, (if P t then g t else 0) - (∑ t ∈ range n, g t) / d| ≤ g 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hg0 0]
  set a : ℕ → ℝ := fun t => (if P t then 1 else 0) - 1 / d
  have D : ∀ t, ∑ s ∈ range t, a s = ((#{s ∈ range t | P s} : ℕ) : ℝ) - t / d := by
    intro t
    simp only [a, sum_sub_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul]
    ring
  have eq : ∑ t ∈ range n, (if P t then g t else 0) - (∑ t ∈ range n, g t) / d =
      ∑ t ∈ range n, g t • a t := by
    have : ∀ t, g t • a t = (if P t then g t else 0) - g t / d := by
      intro t; simp only [a, smul_eq_mul]; split_ifs <;> ring
    rw [sum_congr rfl fun t _ => this t, sum_sub_distrib, sum_div]
  rw [eq, sum_range_by_parts]
  simp only [D, smul_eq_mul]
  have b1 : |g (n - 1) * (((#{s ∈ range n | P s} : ℕ) : ℝ) - n / d)| ≤ g (n - 1) := by
    rw [abs_mul, abs_of_nonneg (hg0 _)]
    exact mul_le_of_le_one_right (hg0 _) (hP n)
  have b2 : |∑ i ∈ range (n - 1), (g (i + 1) - g i) *
      (((#{s ∈ range (i + 1) | P s} : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) / d)| ≤
      ∑ i ∈ range (n - 1), (g i - g (i + 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hg (Nat.le_succ i)))]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (hg (Nat.le_succ i))) (hP (i + 1))
  have tel : ∑ i ∈ range (n - 1), (g i - g (i + 1)) = g 0 - g (n - 1) := by
    rw [sum_range_sub']
  calc _ ≤ |g (n - 1) * (((#{s ∈ range n | P s} : ℕ) : ℝ) - n / d)| +
        |∑ i ∈ range (n - 1), (g (i + 1) - g i) *
          (((#{s ∈ range (i + 1) | P s} : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) / d)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- The counting hypothesis of `abel_class` for a residue class of `ℕ`. -/
lemma nat_class_count (d : ℕ) (hd : 0 < d) (γ : ZMod d) (t : ℕ) :
    |((#((range t).filter fun s : ℕ => (s : ZMod d) = γ) : ℕ) : ℝ) - t / d| ≤ 1 := by
  have h := convex_count (ordConvex_Icc 0 ((t:ℤ) - 1)) d hd γ
  have e1 : #((Icc (0:ℤ) ((t:ℤ) - 1)).filter fun x : ℤ => (x : ZMod d) = γ) = #((range t).filter fun s : ℕ => (s : ZMod d) = γ) := by
    refine card_bij (fun x _ => x.toNat) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_Icc, mem_range] at hx ⊢
      refine ⟨by omega, ?_⟩
      rw [← hx.2]
      have : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx.1.1
      rw [← this]; simp
    · intro x hx y hy hxy
      simp only [mem_filter, mem_Icc] at hx hy
      omega
    · intro s hs
      simp only [mem_filter, mem_range] at hs
      refine ⟨s, ?_, by simp⟩
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by simpa using hs.2⟩
  have e2 : (#(Icc (0:ℤ) ((t:ℤ) - 1)) : ℝ) = t := by
    rw [Int.card_Icc, show (t:ℤ) - 1 + 1 - 0 = t by ring, Int.toNat_natCast]
  rw [e1, e2] at h
  exact h

end Young.FM.Count1
