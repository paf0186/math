/- Source: claude-six-products and codex-young-two, Young/Two/PrimeWeight.lean. -/
import Young.Two.Scale

/-! The explicit prime count used at Level 1. Only the two odd classes modulo four enter. -/

open Real Finset
set_option exponentiation.threshold 2000

namespace Young.Window

noncomputable def thetaAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a % q), Real.log p

/-- The modulus four instance of Bennett et al., Theorem 1.2. -/
def ThetaFour : Prop :=
  ∀ a ∈ ({1, 3} : Finset ℕ), ∀ x : ℝ, 8 * 10 ^ 9 ≤ x →
    |thetaAP x 4 a - x / 2| < (1 / 160) * x / Real.log x

noncomputable def primes (A B : ℝ) : Finset ℕ := (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime

theorem mem_primes {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) {p : ℕ} :
    p ∈ primes A B ↔ (A < p ∧ (p : ℝ) ≤ B) ∧ p.Prime := by
  simp only [primes, mem_filter, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]

theorem theta_diff {A B : ℝ} (hab : A ≤ B) (a : ℕ) :
    thetaAP B 4 a - thetaAP A 4 a =
      ∑ p ∈ primes A B, if p % 4 = a % 4 then Real.log p else 0 := by
  let S := fun x : ℝ => (range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 4 = a % 4)
  have h := Nat.floor_mono hab
  have hs : S A ⊆ S B := by
    intro p hp
    simp only [S, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have he : S B \ S A = (primes A B).filter fun p => p % 4 = a % 4 := by
    ext p
    simp only [S, primes, mem_sdiff, mem_filter, mem_range, mem_Ioc]
    grind
  rw [← sum_filter, ← he, sub_eq_iff_eq_add]
  exact (sum_sdiff hs).symm

theorem prime_weight {A B : ℝ} (ha : 0 ≤ A) (hab : A ≤ B) :
    (thetaAP B 4 1 - thetaAP A 4 1) + (thetaAP B 4 3 - thetaAP A 4 3) ≤
      ∑ p ∈ primes A B, Real.log p := by
  rw [theta_diff hab, theta_diff hab, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := ((mem_primes ha (ha.trans hab)).mp hp).2
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast h.one_le)
  norm_num
  split_ifs <;> first | omega | linarith

theorem theta_error (h4 : ThetaFour) {a : ℕ} (ha : a ∈ ({1, 3} : Finset ℕ))
    {z M : ℝ} (hz : (2 : ℝ) ^ 690 ≤ z) (hzM : z ≤ M) :
    |thetaAP z 4 a - z / 2| ≤ M / 75200 := by
  have hz0 : 8 * 10 ^ 9 ≤ z := le_trans (by norm_num) hz
  have hlog : 470 ≤ Real.log z := by
    have h := Real.log_le_log (by positivity) hz
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  refine (h4 a ha z hz0).le.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

theorem prime_count_of_weight {x : ℝ} (hx : 1900 < x) (hu : x ≤ 2 ^ 21)
    {A B : ℝ} (ha : 2 ^ index x ≤ A) (hb : B ≤ scale x)
    (hlen : B - A = scale x / (4 * slots x))
    (hwt : (B - A) / 2 ≤ ∑ p ∈ primes A B, Real.log p) :
    36 * ((2 : ℝ) ^ index x / (202 * x)) ≤ (primes A B).card := by
  obtain ⟨hq,-,-,-,he⟩ := slots_bounds hx hu
  have hq0 : (0 : ℝ) < slots x := by exact_mod_cast (show 0 < slots x by omega)
  have hp := (index_bounds hx hu).1
  have hA : (2 : ℝ) ^ 690 ≤ A :=
    (pow_le_pow_right₀ (by norm_num) hp).trans ha
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hM : 0 < scale x := by unfold scale; positivity
  have hlen' : 0 < B - A := hlen.symm ▸ (by positivity : 0 < scale x / (4 * slots x))
  have hab : A ≤ B := by linarith
  have ht : 0 < height x := pos_of_mul_pos_left (he.symm ▸ (by linarith : 0 < x)) hq0.le
  have hlog : Real.log (scale x) ≤ 0.7 * height x := by
    rw [scale, Real.log_rpow (by norm_num)]
    nlinarith only [ht, Real.log_two_lt_d9]
  have ht' : (B - A) / 2 ≤ (primes A B).card * (0.7 * height x) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact hwt.trans (sum_le_sum fun p hp' => by
      obtain ⟨⟨-,hpb⟩,hprime⟩ := (mem_primes hA0.le (hA0.le.trans hab)).mp hp'
      exact (Real.log_le_log (by exact_mod_cast hprime.pos) (hpb.trans hb)).trans hlog)
  rw [hlen, div_div, div_le_iff₀ (by positivity)] at ht'
  have hlow : (2 : ℝ) ^ index x ≤ scale x := ha.trans (hab.trans hb)
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  have hh := mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg (α := ℝ) (primes A B).card)
  have hx0 : 0 < x := by linarith
  linarith only [hlow, ht', hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) (primes A B).card) hx0.le]

theorem prime_count (h4 : ThetaFour) {x : ℝ} (hx : 1900 < x) (hu : x ≤ 2 ^ 21)
    {A B : ℝ} (ha : 2 ^ index x ≤ A) (hb : B ≤ scale x)
    (hlen : B - A = scale x / (4 * slots x)) :
    36 * ((2 : ℝ) ^ index x / (202 * x)) ≤ (primes A B).card := by
  obtain ⟨hq,huq,-,-,-⟩ := slots_bounds hx hu
  have hq0 : (0 : ℝ) < slots x := by exact_mod_cast (show 0 < slots x by omega)
  have hq1 : (slots x : ℝ) ≤ 2048 := by exact_mod_cast huq
  have hp := (index_bounds hx hu).1
  have hA : (2 : ℝ) ^ 690 ≤ A :=
    (pow_le_pow_right₀ (by norm_num) hp).trans ha
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hM : 0 < scale x := by unfold scale; positivity
  have hlen' : 0 < B - A := hlen.symm ▸ (by positivity : 0 < scale x / (4 * slots x))
  have hab : A ≤ B := by linarith
  have hloss : 4 * (scale x / 75200) ≤ (B - A) / 2 := by
    rw [hlen, div_div, le_div_iff₀ (by positivity)]
    nlinarith only [hq1, hM]
  have hwt : (B - A) / 2 ≤ ∑ p ∈ primes A B, Real.log p := by
    refine le_trans ?_ (prime_weight hA0.le hab)
    have herr (a : ℕ) (ha' : a ∈ ({1, 3} : Finset ℕ)) :=
      sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (theta_error h4 ha' hA (hab.trans hb)))
    have err (a : ℕ) (ha' : a ∈ ({1, 3} : Finset ℕ)) :=
      neg_le_of_abs_le (theta_error h4 ha' (hA.trans hab) hb)
    linarith only [hloss, herr 1 (by simp), herr 3 (by simp), err 1 (by simp), err 3 (by simp)]
  exact prime_count_of_weight hx hu ha hb hlen hwt

end Young.Window
