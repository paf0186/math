import ListRepair.CleanErasure
import ListRepair.CleanRank
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! First and second moments for the missed Walsh graph trades. -/

open Finset Matrix Classical

namespace ListRepair

noncomputable section

variable {a b : ℕ}

/-- The probability that fresh observations, with retention probability p,
miss the entire support of some trade from the Walsh centre. -/
def cleanMissProb (a b : ℕ) (p : ℝ) : ℝ :=
  CleanErasure.missProb (1 - p) (graphTradeSupport (a := a) (b := b))

def cleanLambda (a b : ℕ) (p : ℝ) : ℝ := -(2 : ℝ) ^ (a + b) * Real.log (1 - p)

def cleanLogN (a b : ℕ) : ℝ := Real.log ((2 : ℝ) ^ (a * b))

theorem cleanMissProb_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    0 ≤ cleanMissProb a b p :=
  CleanErasure.missProb_nonneg (by linarith) (by linarith) _

theorem cleanMissProb_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    cleanMissProb a b p ≤ 1 :=
  CleanErasure.missProb_le_one (by linarith) (by linarith) _

theorem clean_mean {p : ℝ} (hp' : p < 1) :
    CleanErasure.expect (1 - p)
      (CleanErasure.count (graphTradeSupport (a := a) (b := b))) =
      (2 : ℝ) ^ (a * b) * Real.exp (-cleanLambda a b p) := by
  have hpow : (1 - p) ^ (2 ^ (a + b) : ℕ) = Real.exp (-cleanLambda a b p) := by
    rw [cleanLambda, neg_mul, neg_neg, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow,
      Real.exp_natCast_mul, Real.exp_log (by linarith)]
  simp [CleanErasure.expect_count, hpow, graphMap_card]

private theorem clean_pair_probability {p : ℝ} (hp' : p < 1) (M M' : GraphMap a b) :
    (1 - p) ^ (graphTradeSupport M ∪ graphTradeSupport M').card =
      Real.exp (-cleanLambda a b p) ^ 2 *
        Real.exp (cleanLambda a b p / (4 : ℝ) ^ (M - M').rank) := by
  let u := (graphTradeSupport M ∪ graphTradeSupport M').card
  let s := (graphTradeSupport M ∩ graphTradeSupport M').card
  have hsum : (u : ℝ) + s = (2 : ℝ) ^ (a + b) + (2 : ℝ) ^ (a + b) := by
    have h := card_union_add_card_inter (graphTradeSupport M) (graphTradeSupport M')
    rw [graphTradeSupport_card, graphTradeSupport_card] at h
    exact_mod_cast h
  have hs : (s : ℝ) * (4 : ℝ) ^ (M - M').rank = (2 : ℝ) ^ (a + b) := by
    exact_mod_cast graphTrade_inter_card_mul M M'
  have hl : cleanLambda a b p / (4 : ℝ) ^ (M - M').rank =
      -(s : ℝ) * Real.log (1 - p) := by
    apply (div_eq_iff (by positivity)).mpr
    rw [cleanLambda, ← hs]
    ring
  have hq : 0 < 1 - p := by linarith
  change (1 - p) ^ u = _
  calc
    (1 - p) ^ u = Real.exp ((u : ℝ) * Real.log (1 - p)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hq]
    _ = _ := by
      rw [hl, ← Real.exp_natCast_mul, ← Real.exp_add, cleanLambda]
      congr 1
      push_cast
      linear_combination congrArg (fun x : ℝ => x * Real.log (1 - p)) hsum

/-- The normalized second moment is the uniform average over the matrix difference. -/
theorem clean_second_moment {p : ℝ} (hp' : p < 1) :
    let S := graphTradeSupport (a := a) (b := b)
    CleanErasure.expect (1 - p) (fun E => CleanErasure.count S E ^ 2) /
      (CleanErasure.expect (1 - p) (CleanErasure.count S)) ^ 2 =
        (∑ D : GraphMap a b, Real.exp (cleanLambda a b p / (4 : ℝ) ^ D.rank)) /
          (2 : ℝ) ^ (a * b) := by
  dsimp only
  rw [CleanErasure.expect_count_sq, clean_mean hp']
  simp_rw [clean_pair_probability hp', ← mul_sum]
  let f := fun D : GraphMap a b => Real.exp (cleanLambda a b p / (4 : ℝ) ^ D.rank)
  have htranslate (M : GraphMap a b) :
      (∑ M' : GraphMap a b, f (M - M')) = ∑ D, f D :=
    (Equiv.subLeft M).sum_comp f
  change Real.exp (-cleanLambda a b p) ^ 2 * (∑ M, ∑ M', f (M - M')) / _ = _
  simp_rw [htranslate, sum_const, card_univ, graphMap_card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hn : (2 : ℝ) ^ (a * b) ≠ 0 := by positivity
  have he : Real.exp (-cleanLambda a b p) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

theorem clean_miss_le {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    cleanMissProb a b p ≤ Real.exp (cleanLogN a b - cleanLambda a b p) := by
  unfold cleanMissProb
  refine (CleanErasure.missProb_le_mean (by linarith) (by linarith) _).trans_eq ?_
  rw [clean_mean hp', sub_eq_add_neg, Real.exp_add, cleanLogN, Real.exp_log (by positivity)]

theorem clean_lambda_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    0 ≤ cleanLambda a b p := by
  rw [cleanLambda, neg_mul, ← mul_neg]
  exact mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))

private theorem clean_rank_average_le (lam : ℝ) (hlam : 0 ≤ lam) (T : ℕ) :
    (∑ D : GraphMap a b, Real.exp (lam / (4 : ℝ) ^ D.rank)) /
        (2 : ℝ) ^ (a * b) ≤
      Real.exp (lam - cleanLogN a b) +
        Real.exp (((a + b) * T : ℕ) * Real.log 2 + lam / 4 - cleanLogN a b) +
        Real.exp (lam / (4 : ℝ) ^ T) := by
  let f := fun D : GraphMap a b => Real.exp (lam / (4 : ℝ) ^ D.rank)
  let small := fun D : GraphMap a b => if D.rank ≤ T then Real.exp (lam / 4) else 0
  let zero := fun D : GraphMap a b => if D = 0 then Real.exp lam else 0
  let hi := Real.exp (lam / (4 : ℝ) ^ T)
  have hpt (D : GraphMap a b) : f D ≤ zero D + small D + hi := by
    by_cases hD : D = 0
    · subst D
      have hs : 0 ≤ small (0 : GraphMap a b) := by unfold small; split <;> positivity
      have hh : 0 ≤ hi := Real.exp_nonneg _
      simp only [f, zero, ite_eq_left rfl, rank_zero, pow_zero, div_one]
      linarith
    · have h₁ : 1 ≤ D.rank := Nat.one_le_iff_ne_zero.mpr
        fun h => hD ((graphMap_rank_eq_zero D).mp h)
      by_cases hT : D.rank ≤ T
      · have hle : f D ≤ Real.exp (lam / 4) := by
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_left hlam (by norm_num)
            (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) h₁)
        simpa [zero, small, hD, hT] using hle.trans (le_add_of_nonneg_right (Real.exp_nonneg _))
      · have hle : f D ≤ hi := by
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_left hlam (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_of_not_ge hT))
        simpa [zero, small, hD, hT] using hle
  have hz : (∑ D : GraphMap a b, zero D) = Real.exp lam := by simp [zero]
  have hs : (∑ D : GraphMap a b, small D) ≤
      (2 : ℝ) ^ ((a + b) * T) * Real.exp (lam / 4) := by
    simp only [small, ← sum_filter, sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast graphMap_low_rank_card a b T
  have hsum := sum_le_sum (s := (univ : Finset (GraphMap a b))) fun D _ => hpt D
  simp only [sum_add_distrib, hz, sum_const, card_univ, graphMap_card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  have hd : 0 < (2 : ℝ) ^ (a * b) := by positivity
  calc
    _ ≤ (Real.exp lam + (2 : ℝ) ^ ((a + b) * T) * Real.exp (lam / 4) +
          (2 : ℝ) ^ (a * b) * hi) / (2 : ℝ) ^ (a * b) :=
      div_le_div_of_nonneg_right (hsum.trans (by gcongr)) hd.le
    _ = _ := by
      rw [add_div, add_div, mul_div_cancel_left₀ _ hd.ne',
        sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add,
        Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        cleanLogN, Real.exp_neg, Real.exp_log hd]
      simp only [div_eq_mul_inv, hi, mul_assoc]

theorem clean_miss_compl_le {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (T : ℕ) :
    1 - cleanMissProb a b p ≤
      Real.exp (cleanLambda a b p - cleanLogN a b) +
        Real.exp (((a + b) * T : ℕ) * Real.log 2 + cleanLambda a b p / 4 - cleanLogN a b) +
        (Real.exp (cleanLambda a b p / (4 : ℝ) ^ T) - 1) := by
  have hm := CleanErasure.one_sub_missProb_le (q := 1 - p) (by linarith) (by linarith)
    (graphTradeSupport (a := a) (b := b)) (by rw [clean_mean hp']; positivity)
  rw [clean_second_moment hp'] at hm
  have hr := clean_rank_average_le (a := a) (b := b) (cleanLambda a b p) (clean_lambda_nonneg hp hp') T
  change 1 - cleanMissProb a b p ≤ _ at hm
  linarith only [hm, hr]

end

end ListRepair
