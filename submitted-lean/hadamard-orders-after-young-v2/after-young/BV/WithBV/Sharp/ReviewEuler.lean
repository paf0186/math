/- Source: claude-review-cutoff, ReviewEuler.lean. -/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Euler products of smaller-full.tex Appendix B (claude-review-cutoff)

With f_p = p/(p-1), every finite partial product over primes 5 <= p <= N
satisfies
  prod (1 + (f^6 - 1) f^2 / p)   <= 16/5      (E26 < 3.2)
  prod (1 + (f^2 - 1) f / p)     <= 131/100   (E12 < 1.31)
  (9/8) prod (1 + f^16/(p^2-1))  <= 4         (H < 4).
Primes up to 1000 by an exact rational product (kernel `decide`), the
rest by a telescoping bound prod_{n>1000} (1 + k/(n(n-1))) <= 1000/(1000-k)
with factor-wise comparisons proved by polynomial positivity.
-/

namespace ReviewEuler

open Finset

def f26 (p : ℕ) : ℚ := 1 + (((p : ℚ) / (p - 1)) ^ 6 - 1) * ((p : ℚ) / (p - 1)) ^ 2 / p
def f12 (p : ℕ) : ℚ := 1 + (((p : ℚ) / (p - 1)) ^ 2 - 1) * ((p : ℚ) / (p - 1)) / p
def fH (p : ℕ) : ℚ := 1 + ((p : ℚ) / (p - 1)) ^ 16 / ((p : ℚ) ^ 2 - 1)

def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => d < 2 || n % d != 0)

lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmp hdvd => ?_⟩
    rcases h m hmp with h' | h'
    · simp at h'; omega
    · exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · left; simpa using hd2
    · right
      intro hmod
      exact h d (by omega) hd (Nat.dvd_of_mod_eq_zero hmod)

lemma filter_prime (s : Finset ℕ) : s.filter Nat.Prime = s.filter (fun n => isPrimeB n = true) :=
  Finset.filter_congr (fun n _ => (isPrimeB_iff n).symm)

theorem partial26 : ∏ p ∈ (Icc 5 1000).filter (fun n => isPrimeB n = true), f26 p ≤ 31492 / 10000 := by
  decide +kernel
theorem partial12 : ∏ p ∈ (Icc 5 1000).filter (fun n => isPrimeB n = true), f12 p ≤ 12986 / 10000 := by
  decide +kernel
theorem partialH : ∏ p ∈ (Icc 5 1000).filter (fun n => isPrimeB n = true), fH p ≤ 33803 / 10000 := by
  decide +kernel

/-- Telescoping: prod_{N0 < n <= N} (1 + k/(n(n-1))) <= (1 - k/N)/(1 - k/N0). -/
lemma telescope (k N0 : ℚ) (hk : 0 ≤ k) (M : ℕ) (hM : k + 1 < (M : ℚ)) :
    ∀ N, M ≤ N → ∏ n ∈ Ioc M N, (1 + k / ((n : ℚ) * (n - 1)))
      ≤ (1 - k / N) / (1 - k / M) := by
  have hMpos : (0 : ℚ) < M := by linarith
  have hden : (0 : ℚ) < 1 - k / M := by
    rw [sub_pos, div_lt_one hMpos]; linarith
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp [div_self (ne_of_gt hden)]
  | succ N hMN ih =>
    rw [prod_Ioc_succ_top (by omega)]
    have hN : (k + 1 : ℚ) < N := lt_of_lt_of_le hM (by exact_mod_cast hMN)
    have hNpos : (0 : ℚ) < N := by linarith
    have hfac : (0 : ℚ) ≤ 1 + k / (((N + 1 : ℕ) : ℚ) * ((N + 1 : ℕ) - 1)) := by
      push_cast; rw [show ((N : ℚ) + 1 - 1) = N by ring]; positivity
    calc (∏ n ∈ Ioc M N, (1 + k / ((n : ℚ) * (n - 1)))) *
          (1 + k / (((N + 1 : ℕ) : ℚ) * ((N + 1 : ℕ) - 1)))
        ≤ (1 - k / N) / (1 - k / M) * (1 + k / (((N + 1 : ℕ) : ℚ) * ((N + 1 : ℕ) - 1))) :=
          mul_le_mul_of_nonneg_right ih hfac
      _ ≤ (1 - k / ((N + 1 : ℕ) : ℚ)) / (1 - k / M) := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hden.le
          push_cast
          rw [show ((N : ℚ) + 1 - 1) = N by ring]
          have e : (1 - k / N) * (1 + k / ((N + 1) * N))
              = 1 - k / (N + 1) - k ^ 2 / ((N + 1) * N ^ 2) := by
            field_simp; ring
          rw [e]
          have : 0 ≤ k ^ 2 / (((N : ℚ) + 1) * N ^ 2) := by positivity
          linarith

lemma tail_le (k : ℚ) (hk : 0 ≤ k) (hk1 : k + 1 < 1000) (N : ℕ) :
    ∏ n ∈ Ioc 1000 N, (1 + k / ((n : ℚ) * (n - 1))) ≤ 1000 / (1000 - k) := by
  rcases Nat.lt_or_ge N 1000 with h | h
  · rw [Ioc_eq_empty (by omega), prod_empty, le_div_iff₀ (by linarith)]; linarith
  · have := telescope k 1000 hk 1000 (by exact_mod_cast hk1) N h
    refine this.trans ?_
    have hN : (1000 : ℚ) ≤ N := by exact_mod_cast h
    have hNpos : (0 : ℚ) < N := by linarith
    rw [show (1 - k / ((1000 : ℕ) : ℚ)) = (1000 - k) / 1000 by push_cast; ring,
      div_div_eq_mul_div, le_div_iff₀ (by linarith)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : 0 ≤ k / N := by positivity
    nlinarith

/-- Factor comparisons for n > 1000 (n = x + 1000, x >= 1). -/
lemma f26_le (n : ℕ) (hn : 1000 ≤ n) : f26 n ≤ 1 + 7 / ((n : ℚ) * (n - 1)) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold f26
  set x : ℚ := (y : ℚ) with hx
  have hx0 : 0 ≤ x := by positivity
  push_cast
  rw [add_le_add_iff_left]
  have h1 : (0 : ℚ) < 1000 + x - 1 := by linarith
  have h2 : (0 : ℚ) < 1000 + x := by linarith
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show ((1000 + x) ^ 6 / (1000 + x - 1) ^ 6 - 1) = ((1000 + x) ^ 6 - (1000 + x - 1) ^ 6) / (1000 + x - 1) ^ 6 by
    field_simp]
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have key : 0 ≤ 7 * (x + 999) ^ 7 - ((x + 1000) ^ 6 - (x + 999) ^ 6) * (x + 1000) ^ 2 := by
    have : 7 * (x + 999) ^ 7 - ((x + 1000) ^ 6 - (x + 999) ^ 6) * (x + 1000) ^ 2 = 1 * x ^ 7 + 6966 * x ^ 6 + 20796127 * x ^ 5 + 34490634770 * x ^ 4 + 34321269080239 * x ^ 3 + 20491268620716854 * x ^ 2 + 6796634080716708049 * x + 966126770238854048993 := by ring
    rw [this]; positivity
  have e1 : (1000 + x - 1) = x + 999 := by ring
  have e2 : (1000 + x) = x + 1000 := by ring
  rw [e1, e2]
  nlinarith [key, pow_pos h1 8, pow_pos h2 1, mul_pos h1 h2]

lemma f12_le (n : ℕ) (hn : 5 ≤ n) : f12 n ≤ 1 + 3 / ((n : ℚ) * (n - 1)) := by
  unfold f12
  have hn' : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < n - 1 := by linarith
  have h2 : (0 : ℚ) < n := by linarith
  rw [add_le_add_iff_left, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show ((n : ℚ) ^ 2 / (n - 1) ^ 2 - 1) * (n / (n - 1)) = (2 * n - 1) * n / (n - 1) ^ 3 by
    field_simp; ring]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [pow_pos h1 3, mul_pos h1 h2, sq_nonneg ((n : ℚ) - 5)]

lemma fH_le (n : ℕ) (hn : 1000 ≤ n) : fH n ≤ 1 + 2 / ((n : ℚ) * (n - 1)) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold fH
  set x : ℚ := (y : ℚ) with hx
  have hx0 : 0 ≤ x := by positivity
  push_cast
  rw [add_le_add_iff_left]
  have h1 : (0 : ℚ) < 1000 + x - 1 := by linarith
  have h2 : (0 : ℚ) < 1000 + x := by linarith
  have h3 : (0 : ℚ) < (1000 + x) ^ 2 - 1 := by nlinarith
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 0 ≤ 2 * (x + 999) ^ 16 * (x + 1001) - (x + 1000) ^ 17 := by
    have : 2 * (x + 999) ^ 16 * (x + 1001) - (x + 1000) ^ 17 = 1 * x ^ 17 + 16970 * x ^ 16 + 135520208 * x ^ 15 + 676403119120 * x ^ 14 + 2363221827682520 * x ^ 13 + 6133494559952754904 * x ^ 12 + 12245243599876498855280 * x ^ 11 + 19208383743840383744073136 * x ^ 10 + 23967839280040679280331362860 * x ^ 9 + 23925235840600718680891145742860 * x ^ 8 + 19106135464160286369576422982873136 * x ^ 7 + 12136798401679614657918800320031959280 * x ^ 6 + 6057582865479207329630632520015899674904 * x ^ 5 + 2325683040919279880958920559959869174522520 * x ^ 4 + 663294320399600080376560399919905549050079120 * x ^ 3 + 132421760116224064091223039935965149055117360208 * x ^ 2 + 16523107712698928011385762831995654530077360415970 * x ^ 1 + 970207122514911273138862853143274906519120207970002 := by ring
    rw [this]; positivity
  have e1 : (1000 + x - 1) = x + 999 := by ring
  have e2 : (1000 + x) = x + 1000 := by ring
  rw [e1, e2]
  have e3 : (x + 1000) ^ 2 - 1 = (x + 999) * (x + 1001) := by ring
  rw [e3]
  have hp : (0 : ℚ) < x + 999 := by linarith
  nlinarith [key, pow_pos hp 15, mul_pos hp hp]

lemma one_le_f26 (n : ℕ) (hn : 2 ≤ n) : 1 ≤ f26 n := by
  unfold f26
  have h1 : (1 : ℚ) ≤ (n : ℚ) / (n - 1) := by
    rw [le_div_iff₀ (by have h : (2 : ℚ) ≤ n := (by exact_mod_cast hn); linarith)]; linarith
  have : 0 ≤ (((n : ℚ) / (n - 1)) ^ 6 - 1) := by nlinarith [one_le_pow₀ (n := 6) h1]
  have hn0 : (0 : ℚ) < n := by have h : (2 : ℚ) ≤ n := (by exact_mod_cast hn); linarith
  have := div_nonneg (mul_nonneg this (sq_nonneg ((n : ℚ) / (n - 1)))) hn0.le
  linarith

lemma one_le_f12 (n : ℕ) (hn : 2 ≤ n) : 1 ≤ f12 n := by
  unfold f12
  have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℚ) ≤ (n : ℚ) / (n - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have : 0 ≤ (((n : ℚ) / (n - 1)) ^ 2 - 1) := by nlinarith
  have := div_nonneg (mul_nonneg this (by linarith : (0 : ℚ) ≤ (n : ℚ) / (n - 1))) (by linarith : (0 : ℚ) ≤ n)
  linarith

lemma one_le_fH (n : ℕ) (hn : 2 ≤ n) : 1 ≤ fH n := by
  unfold fH
  have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ ((n : ℚ) / (n - 1)) ^ 16 / ((n : ℚ) ^ 2 - 1) := by
    apply div_nonneg (by positivity); nlinarith
  linarith

lemma one_le_prodQ (u : Finset ℕ) (f : ℕ → ℚ) (h : ∀ i ∈ u, 1 ≤ f i) : 1 ≤ ∏ i ∈ u, f i :=
  Finset.prod_induction f (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl h

lemma prod_mono_subset (s t : Finset ℕ) (f : ℕ → ℚ) (hst : s ⊆ t) (h : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 := one_le_prodQ (t \ s) f (fun i hi => h i (Finset.mem_sdiff.mp hi).1)
  have h2 := one_le_prodQ s f (fun i hi => h i (hst hi))
  nlinarith

/-- Generic assembly: split at 1000, bound the head by the computed
partial product and the tail by the telescoping product. -/
lemma assemble (f : ℕ → ℚ) (k U B : ℚ) (hk : 0 ≤ k) (hk1 : k + 1 < 1000)
    (hone : ∀ n, 2 ≤ n → 1 ≤ f n)
    (hcmp : ∀ n, 1000 ≤ n → f n ≤ 1 + k / ((n : ℚ) * (n - 1)))
    (hpart : ∏ p ∈ (Icc 5 1000).filter Nat.Prime, f p ≤ U)
    (hUB : U * (1000 / (1000 - k)) ≤ B) (N : ℕ) :
    ∏ p ∈ (Icc 5 N).filter Nat.Prime, f p ≤ B := by
  rw [← prod_filter_mul_prod_filter_not ((Icc 5 N).filter Nat.Prime) (fun n => n ≤ 1000)]
  have hhead : ∏ p ∈ ((Icc 5 N).filter Nat.Prime).filter (fun n => n ≤ 1000), f p ≤ U := by
    refine le_trans (prod_mono_subset _ _ f ?_ ?_) hpart
    · intro x hx; simp only [mem_filter, mem_Icc] at hx ⊢
      exact ⟨⟨hx.1.1.1, hx.2⟩, hx.1.2⟩
    · intro x hx; simp only [mem_filter, mem_Icc] at hx; exact hone x (by omega)
  have htail : ∏ p ∈ ((Icc 5 N).filter Nat.Prime).filter (fun n => ¬ n ≤ 1000), f p
      ≤ 1000 / (1000 - k) := by
    refine le_trans ?_ (tail_le k hk hk1 N)
    calc ∏ p ∈ ((Icc 5 N).filter Nat.Prime).filter (fun n => ¬ n ≤ 1000), f p
        ≤ ∏ p ∈ ((Icc 5 N).filter Nat.Prime).filter (fun n => ¬ n ≤ 1000),
            (1 + k / ((p : ℚ) * (p - 1))) := by
          apply prod_le_prod₀
          · intro x hx; simp only [mem_filter, mem_Icc] at hx; linarith [hone x (by omega)]
          · intro x hx; simp only [mem_filter, mem_Icc] at hx; exact hcmp x (by omega)
      _ ≤ ∏ n ∈ Ioc 1000 N, (1 + k / ((n : ℚ) * (n - 1))) := by
          apply prod_mono_subset _ _ (fun n => 1 + k / ((n : ℚ) * (n - 1)))
          · intro x hx; simp only [mem_filter, mem_Icc, mem_Ioc] at hx ⊢; omega
          · intro x hx
            simp only [mem_Ioc] at hx
            have : (1000 : ℚ) < x := by exact_mod_cast hx.1
            have : 0 ≤ k / ((x : ℚ) * (x - 1)) := by
              apply div_nonneg hk; nlinarith
            linarith
  have hUpos : 0 ≤ ∏ p ∈ ((Icc 5 N).filter Nat.Prime).filter (fun n => ¬ n ≤ 1000), f p := by
    apply prod_nonneg; intro x hx; simp only [mem_filter, mem_Icc] at hx
    linarith [hone x (by omega)]
  have hheadpos : 0 ≤ ∏ p ∈ ((Icc 5 N).filter Nat.Prime).filter (fun n => n ≤ 1000), f p := by
    apply prod_nonneg; intro x hx; simp only [mem_filter, mem_Icc] at hx
    linarith [hone x (by omega)]
  calc _ ≤ U * (1000 / (1000 - k)) := mul_le_mul hhead htail hUpos (le_trans hheadpos hhead)
    _ ≤ B := hUB

theorem E26_lt (N : ℕ) : ∏ p ∈ (Icc 5 N).filter Nat.Prime, f26 p ≤ 16 / 5 :=
  assemble f26 7 (31492 / 10000) _ (by norm_num) (by norm_num) one_le_f26 f26_le
    (by rw [filter_prime]; exact partial26) (by norm_num) N

theorem E12_lt (N : ℕ) : ∏ p ∈ (Icc 5 N).filter Nat.Prime, f12 p ≤ 131 / 100 :=
  assemble f12 3 (12986 / 10000) _ (by norm_num) (by norm_num) one_le_f12
    (fun n hn => f12_le n (by omega)) (by rw [filter_prime]; exact partial12) (by norm_num) N

theorem H_lt (N : ℕ) : 9 / 8 * ∏ p ∈ (Icc 5 N).filter Nat.Prime, fH p ≤ 4 := by
  have := assemble fH 2 (33803 / 10000) (32 / 9) (by norm_num) (by norm_num) one_le_fH fH_le
    (by rw [filter_prime]; exact partialH) (by norm_num) N
  linarith

/-- Appendix B: the second-moment coefficient with the partial products
below 33,100,000 for every truncation. -/
theorem appB_coefficient (N : ℕ) :
    (80 * 6 / 25 : ℚ) * (80 ^ 2 * 7 ^ 2 / 4) *
      (∏ p ∈ (Icc 5 N).filter Nat.Prime, f26 p) *
      (∏ p ∈ (Icc 5 N).filter Nat.Prime, f12 p) ^ 2 *
      (9 / 8 * ∏ p ∈ (Icc 5 N).filter Nat.Prime, fH p) < 33100000 := by
  have h26 := E26_lt N
  have h12 := E12_lt N
  have hH := H_lt N
  have p26 : 0 ≤ ∏ p ∈ (Icc 5 N).filter Nat.Prime, f26 p :=
    le_trans zero_le_one (one_le_prodQ _ _ (fun i hi => one_le_f26 i
      (by simp only [mem_filter, mem_Icc] at hi; omega)))
  have p12 : 0 ≤ ∏ p ∈ (Icc 5 N).filter Nat.Prime, f12 p :=
    le_trans zero_le_one (one_le_prodQ _ _ (fun i hi => one_le_f12 i
      (by simp only [mem_filter, mem_Icc] at hi; omega)))
  have pH : 0 ≤ 9 / 8 * ∏ p ∈ (Icc 5 N).filter Nat.Prime, fH p := by
    have := one_le_prodQ ((Icc 5 N).filter Nat.Prime) fH (fun i hi => one_le_fH i
      (by simp only [mem_filter, mem_Icc] at hi; omega))
    positivity
  have hsq : (∏ p ∈ (Icc 5 N).filter Nat.Prime, f12 p) ^ 2 ≤ (131 / 100) ^ 2 :=
    pow_le_pow_left₀ p12 h12 2
  calc _ ≤ (80 * 6 / 25 : ℚ) * (80 ^ 2 * 7 ^ 2 / 4) * (16 / 5) * (131 / 100) ^ 2 * 4 := by
        gcongr
    _ < 33100000 := by norm_num

/-! ## H as an Euler product (smaller-full.tex Appendix B)

H = sum over odd h of F(h)^16/h^2, F(h) = prod_{p | h, p >= 5} p/(p-1).
The summand is multiplicative; its local factors are 1 at p = 2,
9/8 at p = 3 and 1 + f_p^16/(p^2-1) at p >= 5. Every partial sum is at
most 4. -/

noncomputable def Ff (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p), ((p : ℝ) / (p - 1))

noncomputable def gH (n : ℕ) : ℝ := if Odd n then Ff n ^ 16 / (n : ℝ) ^ 2 else 0

lemma gH_one : gH 1 = 1 := by simp [gH, Ff]

lemma gH_zero : gH 0 = 0 := by simp [gH]

lemma Ff_mul {m n : ℕ} (h : Nat.Coprime m n) : Ff (m * n) = Ff m * Ff n := by
  unfold Ff
  rw [Nat.Coprime.primeFactors_mul h, Finset.filter_union, Finset.prod_union]
  exact Finset.disjoint_filter_filter h.disjoint_primeFactors

lemma gH_mul {m n : ℕ} (h : Nat.Coprime m n) : gH (m * n) = gH m * gH n := by
  unfold gH
  by_cases om : Odd m <;> by_cases on : Odd n
  · rw [if_pos (om.mul on), if_pos om, if_pos on, Ff_mul h]
    have hm : (m : ℝ) ≠ 0 := by have := om.pos; positivity
    have hn : (n : ℝ) ≠ 0 := by have := on.pos; positivity
    push_cast; field_simp
  all_goals
    rw [if_neg (fun h' => by
      rcases Nat.odd_mul.mp h' with ⟨a, b⟩ <;> simp_all)]
    simp_all

lemma gH_nonneg (n : ℕ) : 0 ≤ gH n := by
  unfold gH Ff; split_ifs
  · apply div_nonneg _ (by positivity)
    apply pow_nonneg; apply Finset.prod_nonneg; intro p hp
    simp only [Finset.mem_filter] at hp
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp.2
    apply div_nonneg <;> linarith
  · exact le_rfl

lemma gH_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    gH (p ^ e) = (if p = 2 then 0 else (if 5 ≤ p then ((p : ℝ) / (p - 1)) ^ 16 else 1))
      * ((1 / (p : ℝ) ^ 2) ^ e) := by
  unfold gH Ff
  rw [Nat.primeFactors_prime_pow (by omega) hp]
  by_cases h2 : p = 2
  · subst h2
    rw [if_neg (by rw [Nat.not_odd_iff_even]; exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)),
      if_pos rfl, zero_mul]
  · have op : Odd (p ^ e) := (hp.odd_of_ne_two h2).pow
    rw [if_pos op, if_neg h2]
    by_cases h5 : 5 ≤ p
    · rw [if_pos h5, Finset.filter_singleton, if_pos h5, Finset.prod_singleton]
      push_cast; rw [← pow_mul, one_div_pow, ← pow_mul]; ring
    · rw [if_neg h5, Finset.filter_singleton, if_neg h5, Finset.prod_empty]
      push_cast; rw [one_div_pow, ← pow_mul]; ring

lemma one_le_prodR (u : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i ∈ u, 1 ≤ f i) : 1 ≤ ∏ i ∈ u, f i :=
  Finset.prod_induction f (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl h

/-- Local factor: `Σ_e gH(p^e) = 1 + c_p/(p^2-1)`. -/
lemma local_gH {p : ℕ} (hp : p.Prime) :
    HasSum (fun e => gH (p ^ e))
      (1 + (if p = 2 then 0 else (if 5 ≤ p then ((p : ℝ) / (p - 1)) ^ 16 else 1)) / ((p : ℝ) ^ 2 - 1)) := by
  set c : ℝ := (if p = 2 then 0 else (if 5 ≤ p then ((p : ℝ) / (p - 1)) ^ 16 else 1))
  set r : ℝ := 1 / (p : ℝ) ^ 2
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := by
    simp only [r]; rw [div_lt_one (by positivity)]; nlinarith
  have geo := hasSum_geometric_of_lt_one r0 r1
  -- terms: e = 0 gives 1, e ≥ 1 gives c r^e
  have key : (fun e => gH (p ^ e)) = fun e => (if e = 0 then 1 else 0) + c * (r ^ e - (if e = 0 then 1 else 0)) := by
    funext e
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [gH_one]
    · rw [gH_prime_pow hp he]
      simp only [show e ≠ 0 by omega, if_false, c, r]; ring
  rw [key]
  have h1 : HasSum (fun e : ℕ => (if e = 0 then (1 : ℝ) else 0)) 1 := by
    convert hasSum_ite_eq 0 (1 : ℝ) using 1
  have h2 : HasSum (fun e : ℕ => c * (r ^ e - (if e = 0 then 1 else 0))) (c * ((1 - r)⁻¹ - 1)) :=
    (geo.sub h1).mul_left c
  convert h1.add h2 using 1
  have : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have : (1 : ℝ) - r ≠ 0 := by linarith
  simp only [r]; field_simp; ring

lemma summable_local {p : ℕ} (hp : p.Prime) : Summable (fun e => ‖gH (p ^ e)‖) := by
  have := (local_gH hp).summable
  simpa [Real.norm_eq_abs, abs_of_nonneg (gH_nonneg _)] using this

theorem gH_smooth (X : ℕ) :
    HasSum (fun m : X.smoothNumbers => gH m)
      (∏ p ∈ X.primesBelow, ∑' e : ℕ, gH (p ^ e)) :=
  (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum gH_one
    (fun h => gH_mul h) (fun hp => summable_local hp) X).2

lemma local_value {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, gH (p ^ e) = if p = 2 then 1 else if p = 3 then 9 / 8 else (fH p : ℝ) := by
  rw [(local_gH hp).tsum_eq]
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h3 : p = 3
  · subst h3; norm_num
  have h5 : 5 ≤ p := by
    have := hp.two_le
    rcases (show p = 4 ∨ 5 ≤ p by omega) with h4 | h4
    · exact absurd (h4 ▸ hp) (by decide)
    · exact h4
  rw [if_neg h2, if_neg h2, if_neg h3, if_pos h5, fH]
  push_cast; ring

lemma one_le_local {p : ℕ} (hp : p.Prime) : 1 ≤ ∑' e : ℕ, gH (p ^ e) := by
  rw [local_value hp]
  split_ifs with h2 h3
  · exact le_rfl
  · norm_num
  · have := one_le_fH p hp.two_le; exact_mod_cast this

/-- Every partial sum of `H = Σ_{h odd} F(h)^16/h^2` is at most 4. -/
theorem H_partial (X : ℕ) : ∑ h ∈ Finset.range X, gH h ≤ 4 := by
  have hs := gH_smooth X
  -- partial sum ≤ sum over smooth numbers
  have step1 : ∑ h ∈ Finset.range X, gH h ≤ ∏ p ∈ X.primesBelow, ∑' e : ℕ, gH (p ^ e) := by
    rw [← hs.tsum_eq]
    have hsub : ∑ h ∈ Finset.range X, gH h
        = ∑ m ∈ (Finset.range X).subtype (· ∈ X.smoothNumbers), gH m := by
      rw [Finset.sum_subtype_eq_sum_filter]
      symm; apply Finset.sum_filter_of_ne
      intro h hh hne
      have h0 : h ≠ 0 := by rintro rfl; exact hne gH_zero
      rw [Nat.mem_smoothNumbers']
      intro q hq hdvd
      exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd) (Finset.mem_range.mp hh)
    rw [hsub]
    exact hs.summable.sum_le_tsum _ (fun i _ => gH_nonneg i)
  refine step1.trans ?_
  -- product over primes below X
  rw [← Finset.prod_filter_mul_prod_filter_not X.primesBelow (fun p => 5 ≤ p)]
  have small : ∏ p ∈ X.primesBelow.filter (fun p => ¬ 5 ≤ p), ∑' e : ℕ, gH (p ^ e) ≤ 9 / 8 := by
    have sub : X.primesBelow.filter (fun p => ¬ 5 ≤ p) ⊆ {2, 3} := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
      have := hp.1.2.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with h | h | h
      · left; exact h
      · right; exact h
      · exact absurd (h ▸ hp.1.2) (by decide)
    calc _ ≤ ∏ p ∈ ({2, 3} : Finset ℕ), ∑' e : ℕ, gH (p ^ e) := by
          rw [← Finset.prod_sdiff sub]
          have h1 : 1 ≤ ∏ p ∈ ({2, 3} : Finset ℕ) \ X.primesBelow.filter (fun p => ¬ 5 ≤ p),
              ∑' e : ℕ, gH (p ^ e) := by
            apply one_le_prodR
            intro i hi
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi.1 with rfl | rfl
            · exact one_le_local Nat.prime_two
            · exact one_le_local Nat.prime_three
          have h2 : 0 ≤ ∏ p ∈ X.primesBelow.filter (fun p => ¬ 5 ≤ p), ∑' e : ℕ, gH (p ^ e) :=
            Finset.prod_nonneg (fun i _ => le_trans zero_le_one (one_le_local
              (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp ‹_›).1)))
          nlinarith
      _ = 9 / 8 := by
          rw [Finset.prod_pair (by decide), local_value Nat.prime_two, local_value Nat.prime_three]
          norm_num
  have large : ∏ p ∈ X.primesBelow.filter (fun p => 5 ≤ p), ∑' e : ℕ, gH (p ^ e)
      ≤ ((∏ p ∈ (Icc 5 X).filter Nat.Prime, fH p : ℚ) : ℝ) := by
    push_cast
    calc _ = ∏ p ∈ X.primesBelow.filter (fun p => 5 ≤ p), (fH p : ℝ) := by
          apply Finset.prod_congr rfl; intro p hp
          simp only [Finset.mem_filter, Nat.mem_primesBelow] at hp
          rw [local_value hp.1.2, if_neg (by omega), if_neg (by omega)]
      _ ≤ ∏ p ∈ (Icc 5 X).filter Nat.Prime, (fH p : ℝ) := by
          rw [← Finset.prod_sdiff (show X.primesBelow.filter (fun p => 5 ≤ p) ⊆
            (Icc 5 X).filter Nat.Prime by
              intro p hp
              simp only [Finset.mem_filter, Nat.mem_primesBelow, mem_Icc] at hp ⊢
              exact ⟨⟨hp.2, by omega⟩, hp.1.2⟩)]
          have h1 : 1 ≤ ∏ p ∈ (Icc 5 X).filter Nat.Prime \ X.primesBelow.filter (fun p => 5 ≤ p),
              (fH p : ℝ) := by
            apply one_le_prodR
            intro i hi
            simp only [Finset.mem_sdiff, Finset.mem_filter, mem_Icc] at hi
            have h := one_le_fH i (by omega)
            exact_mod_cast h
          have h2 : 0 ≤ ∏ p ∈ X.primesBelow.filter (fun p => 5 ≤ p), (fH p : ℝ) := by
            apply Finset.prod_nonneg; intro i hi
            simp only [Finset.mem_filter] at hi
            have h := one_le_fH i (by omega)
            have : (1 : ℝ) ≤ ((fH i : ℚ) : ℝ) := by exact_mod_cast h
            linarith
          nlinarith
  have hH : (9 / 8 : ℝ) * ((∏ p ∈ (Icc 5 X).filter Nat.Prime, fH p : ℚ) : ℝ) ≤ 4 := by
    have h := H_lt X
    have h' : (((9 / 8 : ℚ) * ∏ p ∈ (Icc 5 X).filter Nat.Prime, fH p : ℚ) : ℝ) ≤ ((4 : ℚ) : ℝ) :=
      Rat.cast_le.mpr h
    push_cast at h' ⊢
    linarith
  have l0 : 0 ≤ ∏ p ∈ X.primesBelow.filter (fun p => 5 ≤ p), ∑' e : ℕ, gH (p ^ e) :=
    Finset.prod_nonneg (fun i hi => le_trans zero_le_one (one_le_local
      (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hi).1)))
  calc _ ≤ (9 / 8 : ℝ) * ((∏ p ∈ (Icc 5 X).filter Nat.Prime, fH p : ℚ) : ℝ) := by
        rw [mul_comm]; exact mul_le_mul small large l0 (by norm_num)
    _ ≤ 4 := hH

/-- The full identity: `H = Σ' gH = ∏' p, local factor` (Mathlib's Euler product). -/
theorem H_euler : ∑' n, gH n = ∏' p : Nat.Primes, ∑' e : ℕ, gH ((p : ℕ) ^ e) := by
  have hsum : Summable (fun n => ‖gH n‖) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (gH_nonneg _)]
    exact summable_of_sum_range_le gH_nonneg H_partial
  exact (EulerProduct.eulerProduct_tprod gH_one (fun h => gH_mul h) hsum gH_zero).symm

end ReviewEuler
