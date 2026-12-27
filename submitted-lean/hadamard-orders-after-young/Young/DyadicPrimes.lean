import Mathlib

/- The central binomial argument is from the young project, Young.Six.Section1. -/

open Real Finset
namespace Young.Dyadic

/-- The central binomial coefficient is at most the small-prime part times the primes
in `(n, 2n]`. -/
theorem centralBinom_le_primes (n : ℕ) (n_large : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let f x := x ^ n.centralBinom.factorization x
  have split : ∏ x ∈ range (2 * n + 1), f x =
      (∏ x ∈ range (2 * n / 3 + 1), f x) * ∏ x ∈ Ico (2 * n / 3 + 1) (2 * n + 1), f x :=
    (prod_range_mul_prod_Ico f (by omega)).symm
  rw [← Nat.prod_pow_factorization_centralBinom, split]
  apply mul_le_mul'
  · let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · have one : ∀ x ∈ Ico (2 * n / 3 + 1) (2 * n + 1), x ∉ (Ioc n (2 * n)).filter Nat.Prime →
        f x = 1 := by
      intro x hx hn
      simp only [mem_Ico] at hx
      simp only [mem_filter, mem_Ioc, not_and] at hn
      dsimp only [f]
      by_cases px : x.Prime
      · have xle : x ≤ n := by
          by_contra c
          exact hn ⟨by omega, by omega⟩ px
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large xle (by omega),
          pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime _ px, pow_zero]
    calc ∏ x ∈ Ico (2 * n / 3 + 1) (2 * n + 1), f x
        = ∏ x ∈ (Ico (2 * n / 3 + 1) (2 * n + 1)).filter
            (· ∈ (Ioc n (2 * n)).filter Nat.Prime), f x := by
          rw [prod_filter]
          refine prod_congr rfl fun x hx => ?_
          split_ifs with c
          · rfl
          · exact one x hx c
      _ ≤ ∏ x ∈ (Ioc n (2 * n)).filter Nat.Prime, f x := by
          refine prod_le_prod_of_subset_of_one_le' (fun x hx => (mem_filter.1 hx).2) ?_
          intro x hx _
          exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (mem_filter.1 hx).2.ne_zero)
      _ ≤ _ := by
          refine prod_le_prod' fun p hp => ?_
          obtain ⟨h1, h2⟩ := mem_filter.1 hp
          rw [mem_Ioc] at h1
          refine (pow_right_mono₀ h2.one_lt.le ?_).trans (pow_one p).le
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.factorization_choose_le_one (by nlinarith)

/-- At least `0.66 * 2^r / (r+1)` primes in `(2^r, 2^(r+1)]`. -/
theorem primes_count (r : ℕ) (hr : 690 ≤ r) :
    0.66 * (2:ℝ) ^ r ≤ ((r:ℝ) + 1) * ((Ioc (2^r) (2 * 2^r)).filter Nat.Prime).card := by
  set n := 2 ^ r with hn
  set T := ((Ioc n (2 * n)).filter Nat.Prime).card
  have n_large : 2 < n := by
    rw [hn]; calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have cb := centralBinom_le_primes n n_large
  have pc : ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p ≤ (2 * n) ^ T :=
    prod_le_pow_card _ _ _ fun p hp => (mem_Ioc.1 (mem_filter.1 hp).1).2
  have four := Nat.four_pow_le_two_mul_self_mul_centralBinom n (by omega)
  have two_n : 2 * n = 2 ^ (r + 1) := by rw [hn, pow_succ]; ring
  set q := Nat.sqrt (2 * n)
  have total : 4 ^ n ≤ 2 ^ ((r + 1) * (1 + q + T)) * 4 ^ (2 * n / 3) := by
    calc 4 ^ n ≤ 2 * n * ((2 * n) ^ q * 4 ^ (2 * n / 3) * (2 * n) ^ T) :=
          four.trans (Nat.mul_le_mul_left _ (cb.trans (Nat.mul_le_mul_left _ pc)))
      _ = (2 * n) ^ (1 + q + T) * 4 ^ (2 * n / 3) := by ring
      _ = _ := by rw [two_n, ← pow_mul]
  have exps : 2 * n ≤ (r + 1) * (1 + q + T) + 2 * (2 * n / 3) := by
    have e1 : (4:ℕ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    have e2 : (4:ℕ) ^ (2 * n / 3) = 2 ^ (2 * (2 * n / 3)) := by rw [pow_mul]; norm_num
    have : (2:ℕ) ^ (2 * n) ≤ 2 ^ ((r + 1) * (1 + q + T) + 2 * (2 * n / 3)) := by
      rw [pow_add, ← e1, ← e2]; exact total
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hq : q ≤ 2 ^ (r / 2 + 1) := by
    calc q ≤ Nat.sqrt ((2 ^ (r / 2 + 1)) ^ 2) := by
          apply Nat.sqrt_le_sqrt
          rw [two_n, ← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = _ := Nat.sqrt_eq' _
  -- 150 (r+1) (1 + 2^(r/2+1)) ≤ 2^r
  have small : 150 * (r + 1) * (1 + 2 ^ (r / 2 + 1)) ≤ 2 ^ r := by
    set u := r / 2 with hu
    have u_ge : 345 ≤ u := by omega
    have r_le : r ≤ 2 * u + 1 := by omega
    have pu : 1200 * (u + 1) ≤ 2 ^ u := by
      have : u - 11 < 2 ^ (u - 11) := Nat.lt_two_pow_self
      have e : 2 ^ u = 2 ^ 11 * 2 ^ (u - 11) := by rw [← pow_add]; congr 1; omega
      have : (2:ℕ) ^ 11 = 2048 := by norm_num
      rw [e]; omega
    have one : 1 ≤ 2 ^ (u + 1) := Nat.one_le_two_pow
    calc 150 * (r + 1) * (1 + 2 ^ (u + 1)) ≤ 150 * (2 * u + 2) * (2 * 2 ^ (u + 1)) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = 1200 * (u + 1) * 2 ^ u := by rw [pow_succ]; ring
      _ ≤ 2 ^ u * 2 ^ u := Nat.mul_le_mul_right _ pu
      _ = 2 ^ (2 * u) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : 2 * n ≤ 3 * ((r + 1) * T) + 3 * ((r + 1) * (1 + 2 ^ (r / 2 + 1))) := by
    have : (r + 1) * (1 + q + T) ≤ (r + 1) * T + (r + 1) * (1 + 2 ^ (r / 2 + 1)) := by
      have := Nat.mul_le_mul_left (r + 1) (show 1 + q ≤ 1 + 2 ^ (r / 2 + 1) by omega)
      nlinarith
    have : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le _ _
    omega
  have keyR : (2 * n : ℝ) ≤ 3 * ((r + 1) * T) + 3 * ((r + 1) * (1 + 2 ^ (r / 2 + 1))) := by
    exact_mod_cast key
  have smallR : (150 * (r + 1) * (1 + 2 ^ (r / 2 + 1)) : ℝ) ≤ n := by
    rw [hn]; exact_mod_cast small
  have hnR : (n:ℝ) = 2 ^ r := by rw [hn]; push_cast; rfl
  rw [← hnR]
  have Tn : (0:ℝ) ≤ T := Nat.cast_nonneg _
  nlinarith


theorem count_Ico {j : ℕ} (hj : 690 ≤ j) :
    0.66 * (2:ℝ)^j ≤ ((j:ℝ)+1) * ((Ico (2^j) (2^(j+1))).filter Nat.Prime).card := by
  apply (primes_count j hj).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨h,pr⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  rw [pow_succ,mul_comm (2^j)]
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lo.le,lt_of_le_of_ne hi ?_⟩,pr⟩
  intro eq
  have : 2 ∣ p := by rw [eq]; exact dvd_mul_right 2 _
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp this
  have : 2^1 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Young.Dyadic
