/- Source: claude-six-products, Young/Six/Section1.lean. -/
import Young.Filler.Defs
import Mathlib.NumberTheory.Bertrand

/-!
# smaller-full.tex Section 1

The prime count uses the central binomial bound from Mathlib's proof of
Bertrand's postulate, not BMOR.
-/

open Real Finset

namespace Young.Filler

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
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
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
          refine prod_le_prod_of_subset_of_one_le (fun x hx => (mem_filter.1 hx).2) ?_
          intro x hx _
          exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (mem_filter.1 hx).2.ne_zero)
      _ ≤ _ := by
          refine prod_le_prod fun p hp => ?_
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


section params
variable {h m : ℕ}

theorem logb_two_pow (k : ℕ) : logb 2 ((2:ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem m_pos (large : 3900 < m.log2 + 1) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp at large
  · exact h0

theorem logb_m (large : 3900 < m.log2 + 1) :
    ((m.log2 + 1 : ℕ) : ℝ) - 1 ≤ logb 2 m ∧ logb 2 m < ((m.log2 + 1 : ℕ) : ℝ) := by
  have mp := m_pos large
  have lo : 2 ^ m.log2 ≤ m := Nat.log2_self_le mp.ne'
  have hi : m < 2 ^ (m.log2 + 1) := Nat.lt_log2_self
  have loR : ((2:ℝ) ^ m.log2) ≤ m := by exact_mod_cast lo
  have hiR : (m:ℝ) < (2:ℝ) ^ (m.log2 + 1) := by exact_mod_cast hi
  constructor
  · have := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr loR
    rw [logb_two_pow] at this
    push_cast; linarith
  · have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hiR
    rw [logb_two_pow] at this
    exact this

theorem h_pos (hh : h = 3 ∨ h = 6) : (0:ℝ) < h := by
  rcases hh with rfl | rfl <;> norm_num

theorem logb_h (hh : h = 3 ∨ h = 6) : 1 < logb 2 (h:ℝ) ∧ logb 2 (h:ℝ) < 3 := by
  have hp := h_pos hh
  have h2 : (2:ℝ) < h := by rcases hh with rfl | rfl <;> norm_num
  have h8 : (h:ℝ) < 2 ^ 3 := by rcases hh with rfl | rfl <;> norm_num
  constructor
  · have := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  · have := Real.logb_lt_logb (b := 2) (by norm_num) hp h8
    rwa [logb_two_pow] at this

theorem N_pos (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) : 0 < N h m := by
  have := m_pos large
  have := h_pos hh
  unfold N; positivity

theorem two_t (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    2 * t h m = logb 2 m + 1 - logb 2 h := by
  have mp : (0:ℝ) < m := by exact_mod_cast m_pos large
  have hp := h_pos hh
  unfold t X N
  rw [Real.logb, Real.log_sqrt (by positivity), Real.log_div (by positivity) hp.ne',
    Real.log_mul (by norm_num) mp.ne', Real.logb, Real.logb]
  have : Real.log 2 ≠ 0 := by positivity
  field_simp
  ring

theorem t_lo (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    (((m.log2 + 1 : ℕ) : ℝ) - 3) / 2 < t h m := by
  have := two_t hh large
  have := logb_m large
  have := logb_h hh
  linarith

theorem t_hi (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    2 * t h m < ((m.log2 + 1 : ℕ) : ℝ) := by
  have := two_t hh large
  have := logb_m large
  have := logb_h hh
  linarith

theorem t_gt' (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) : 1900 < t h m := by
  have := t_lo hh large
  have : (3901:ℝ) ≤ ((m.log2 + 1 : ℕ) : ℝ) := by exact_mod_cast large
  linarith

theorem X_pos (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) : 0 < X h m :=
  Real.sqrt_pos.mpr (N_pos hh large)

theorem X_eq' (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) : X h m = 2 ^ t h m := by
  unfold t
  rw [Real.rpow_logb (by norm_num) (by norm_num) (X_pos hh large)]

theorem N_eq' (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) : N h m = X h m ^ 2 := by
  unfold X
  rw [Real.sq_sqrt (N_pos hh large).le]

theorem logb_le_lin {x : ℝ} (hx : 0 < x) : logb 2 x ≤ x / 1400 + 10 := by
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  have e : Real.log x = Real.log (x / 2048) + 11 * Real.log 2 := by
    rw [Real.log_div hx.ne' (by norm_num), show (2048:ℝ) = 2 ^ 11 by norm_num, Real.log_pow]
    push_cast; ring
  have le := Real.log_le_sub_one_of_pos (show 0 < x / 2048 by positivity)
  rw [Real.logb, div_le_iff₀ (by positivity)]
  nlinarith

theorem r_lo' : 64 * logb 2 (t h m) ≤ r h m := Nat.le_ceil _

theorem logb_t_pos (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    0 < logb 2 (t h m) := Real.logb_pos (by norm_num) (by linarith [t_gt' hh large])

theorem r_hi' (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    (r h m : ℝ) ≤ 64 * logb 2 (t h m) + 1 :=
  (Nat.ceil_lt_add_one (by linarith [logb_t_pos hh large])).le

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1000 in
theorem r_ge' (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) : 690 ≤ r h m := by
  have tg := t_gt' hh large
  have big : (2:ℝ) ^ 689 < t h m ^ 64 := by
    calc (2:ℝ) ^ 689 < 1900 ^ 64 := by exact_mod_cast (show (2:ℕ) ^ 689 < 1900 ^ 64 by norm_num)
      _ ≤ t h m ^ 64 := by gcongr
  have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) big
  rw [logb_two_pow, Real.logb_pow] at this
  have : (689:ℝ) < r h m := by have := r_lo' (h := h) (m := m); push_cast at *; linarith
  exact_mod_cast this

theorem r_le_t (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    (r h m : ℝ) ≤ 0.4 * t h m := by
  have := r_hi' hh large
  have := logb_le_lin (show 0 < t h m by linarith [t_gt' hh large])
  have := t_gt' hh large
  linarith

theorem P0_eq : (P0 h m : ℝ) = 2 ^ (r h m) := by unfold P0; push_cast; rfl

theorem P0_ge (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    1000 * t h m ≤ P0 h m := by
  have tg := t_gt' hh large
  have tp : 0 < t h m := by linarith
  have e : (2:ℝ) ^ (64 * logb 2 (t h m)) = t h m ^ 64 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) tp]
    norm_cast
  have : t h m ^ 64 ≤ P0 h m := by
    rw [← e, P0_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) r_lo'
  have : 1000 * t h m ≤ t h m ^ 64 := by
    have : (1000:ℝ) ≤ t h m ^ 63 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num) : t h m ≤ t h m ^ 63)
    calc 1000 * t h m ≤ t h m ^ 63 * t h m := mul_le_mul_of_nonneg_right this tp.le
      _ = _ := (pow_succ _ 63).symm
  linarith

end params

namespace Setup
variable (σ : Setup)

theorem t_pos : 0 < t σ.h σ.m := by linarith [t_gt' σ.h_cases σ.large]

theorem P_nonempty' : σ.P.Nonempty := by
  have tp := σ.t_pos
  have : (0:ℝ) < P0 σ.h σ.m / (202 * t σ.h σ.m) := by rw [P0_eq]; positivity
  have := this.trans_le σ.card
  exact Finset.card_pos.mp (by exact_mod_cast this)

theorem P0_lt_b' : P0 σ.h σ.m < σ.b := by
  obtain ⟨p, hp⟩ := σ.P_nonempty'
  exact (σ.gt p hp).trans_le (σ.le p hp)

theorem b_pos : (0:ℝ) < σ.b := by
  have := σ.P0_lt_b'; exact_mod_cast (Nat.zero_le _).trans_lt this

theorem logb_b : (σ.r' : ℝ) < logb 2 σ.b ∧ logb 2 σ.b ≤ σ.r' + 1 := by
  have lt : ((2:ℝ) ^ σ.r') < σ.b := by
    have := σ.P0_lt_b'; rw [← P0_eq]; exact_mod_cast this
  have le : (σ.b : ℝ) ≤ 2 ^ (σ.r' + 1) := by
    have := σ.b_le; rw [pow_succ, mul_comm]
    have : (σ.b:ℝ) ≤ 2 * (P0 σ.h σ.m : ℝ) := by exact_mod_cast this
    rwa [P0_eq] at this
  constructor
  · have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) lt
    rwa [logb_two_pow] at this
  · have := (Real.logb_le_logb (b := 2) (by norm_num) σ.b_pos (by positivity)).mpr le
    rw [logb_two_pow] at this; push_cast at this; exact this

theorem logb_b_pos : 0 < logb 2 (σ.b : ℝ) := by
  have := σ.logb_b.1; have : (0:ℝ) ≤ σ.r' := by positivity
  linarith

theorem two_le_q : 2 ≤ t σ.h σ.m / logb 2 σ.b := by
  have := σ.logb_b
  have := r_le_t σ.h_cases σ.large
  have := t_gt' σ.h_cases σ.large
  rw [le_div_iff₀ σ.logb_b_pos]
  simp only [r'] at *
  linarith

theorem floor_eq : σ.k + 1 = ⌊t σ.h σ.m / logb 2 σ.b⌋₊ := by
  have : 2 ≤ ⌊t σ.h σ.m / logb 2 σ.b⌋₊ := Nat.le_floor (by exact_mod_cast σ.two_le_q)
  unfold k; omega

theorem k1_le : ((σ.k : ℝ) + 1) * logb 2 σ.b ≤ t σ.h σ.m := by
  have := Nat.floor_le (show 0 ≤ t σ.h σ.m / logb 2 σ.b by linarith [σ.two_le_q])
  rw [← σ.floor_eq] at this; push_cast at this
  rwa [le_div_iff₀ σ.logb_b_pos] at this

theorem k2_gt : t σ.h σ.m < ((σ.k : ℝ) + 2) * logb 2 σ.b := by
  have := Nat.lt_floor_add_one (t σ.h σ.m / logb 2 σ.b)
  rw [← σ.floor_eq] at this; push_cast at this
  rw [div_lt_iff₀ σ.logb_b_pos] at this
  linarith

theorem k_pos' : 1 ≤ σ.k := by
  have : 2 ≤ ⌊t σ.h σ.m / logb 2 σ.b⌋₊ := Nat.le_floor (by exact_mod_cast σ.two_le_q)
  unfold k; omega

theorem kr_le' : (σ.k : ℝ) * σ.r' ≤ t σ.h σ.m := by
  have := σ.k1_le
  have := σ.logb_b.1
  have kn : (0:ℝ) ≤ σ.k := by positivity
  have := σ.logb_b_pos
  nlinarith

theorem b_pow (n : ℕ) : (σ.b : ℝ) ^ n = 2 ^ (n * logb 2 σ.b) := by
  conv_lhs => rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) σ.b_pos]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

theorem b_le_D0' : (σ.b : ℝ) ≤ σ.D0 := by
  unfold D0
  rw [le_div_iff₀ (by have := σ.b_pos; positivity), ← pow_succ', σ.b_pow,
    X_eq' σ.h_cases σ.large]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast; exact σ.k1_le

theorem D0_lt' : σ.D0 < (σ.b : ℝ) ^ 2 := by
  unfold D0
  rw [div_lt_iff₀ (by have := σ.b_pos; positivity), ← pow_add, σ.b_pow,
    X_eq' σ.h_cases σ.large]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  push_cast; linarith [σ.k2_gt]

theorem D0_large : 1000 ≤ σ.D0 := by
  have := σ.b_le_D0'
  have := P0_ge σ.h_cases σ.large
  have : (P0 σ.h σ.m : ℝ) < σ.b := by exact_mod_cast σ.P0_lt_b'
  have := t_gt' σ.h_cases σ.large
  nlinarith

theorem F_mem' : ∀ f ∈ σ.F, σ.D0 / 2 ≤ f ∧ (f : ℝ) ≤ σ.D0 := by
  intro f hf
  have hf : f ∈ Icc ⌈σ.D0 / 2⌉₊ ⌊σ.D0⌋₊ := σ.F_sub hf
  rw [mem_Icc] at hf
  constructor
  · exact (Nat.le_ceil _).trans (by exact_mod_cast hf.1)
  · exact (show (f:ℝ) ≤ ⌊σ.D0⌋₊ by exact_mod_cast hf.2).trans
      (Nat.floor_le (by linarith [σ.D0_large]))

theorem Ffull_card : σ.D0 / 2 - 1 ≤ σ.Ffull.card := by
  have D := σ.D0_large
  have c1 := Nat.ceil_lt_add_one (show 0 ≤ σ.D0 / 2 by linarith)
  have f1 := Nat.lt_floor_add_one σ.D0
  have le : ⌈σ.D0 / 2⌉₊ ≤ ⌊σ.D0⌋₊ + 1 := by
    have : (⌈σ.D0 / 2⌉₊ : ℝ) < ⌊σ.D0⌋₊ + 1 := by linarith
    exact_mod_cast this.le
  rw [Ffull_eq, Nat.card_Icc, Nat.cast_sub le]
  push_cast
  linarith

theorem F_card' : σ.D0 / 3 ≤ σ.F.card := by
  have D := σ.D0_large
  have h1 := σ.Ffull_card
  have h2 : (σ.Ffull.card : ℝ) ≤ σ.F.card + (σ.Ffull.card / 16 : ℕ) := by
    exact_mod_cast σ.F_big
  have h3 : ((σ.Ffull.card / 16 : ℕ) : ℝ) ≤ σ.Ffull.card / 16 := Nat.cast_div_le
  linarith

theorem V_mem' : ∀ q ∈ σ.Pi, 0.99 ≤ σ.V q ∧ σ.V q ≤ 1 := by
  intro q hq
  have mem : ∀ i, q i ∈ σ.P := by
    intro i; exact Fintype.mem_piFinset.mp hq i
  have bp := σ.b_pos
  have bk : (0:ℝ) < (σ.b:ℝ) ^ σ.k := by positivity
  set c := 1 - (σ.r' : ℝ) / (100 * t σ.h σ.m) with hc
  have tp := σ.t_pos
  have rt := r_le_t σ.h_cases σ.large
  have c0 : 0 ≤ c := by
    rw [hc, sub_nonneg, div_le_one (by positivity)]; simp only [r'] at *; linarith
  constructor
  · have lower : (σ.b * c) ^ σ.k ≤ ∏ i, (q i : ℝ) := by
      rw [← Fin.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => σ.lower _ (mem i))
    have bern : 1 + (σ.k : ℝ) * (-((σ.r' : ℝ) / (100 * t σ.h σ.m))) ≤ c ^ σ.k := by
      have := one_add_mul_le_pow (a := -((σ.r' : ℝ) / (100 * t σ.h σ.m)))
        (by
          have : (σ.r' : ℝ) / (100 * t σ.h σ.m) ≤ 1 := by
            rw [div_le_one (by positivity)]; simp only [r'] at *; linarith
          linarith) σ.k
      simpa [hc, sub_eq_add_neg] using this
    have kr : (σ.k : ℝ) * ((σ.r' : ℝ) / (100 * t σ.h σ.m)) ≤ 0.01 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := σ.kr_le'; linarith
    unfold V
    rw [le_div_iff₀ bk]
    calc (0.99:ℝ) * σ.b ^ σ.k ≤ c ^ σ.k * σ.b ^ σ.k := by
          apply mul_le_mul_of_nonneg_right _ bk.le; nlinarith
      _ = (σ.b * c) ^ σ.k := (mul_pow _ _ _).symm.trans (by rw [mul_comm])
      _ ≤ _ := lower
  · unfold V
    rw [div_le_one bk, ← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => by exact_mod_cast σ.le _ (mem i))

theorem basic : σ.Basic where
  t_gt := t_gt' σ.h_cases σ.large
  X_eq := X_eq' σ.h_cases σ.large
  N_eq := N_eq' σ.h_cases σ.large
  r_ge := r_ge' σ.h_cases σ.large
  r_lo := r_lo'
  r_hi := r_hi' σ.h_cases σ.large
  P0_lt_b := σ.P0_lt_b'
  k_pos := σ.k_pos'
  kr_le := σ.kr_le'
  b_le_D0 := σ.b_le_D0'
  D0_lt := σ.D0_lt'
  P_nonempty := σ.P_nonempty'
  F_mem := σ.F_mem'
  F_card := σ.F_card'
  V_mem := σ.V_mem'

end Setup

/-- The arithmetic in the pigeonhole step. -/
theorem window_count {T J n0 t r : ℝ} (hT : 0.66 * n0 ≤ (r + 1) * T) (hJ1 : 1 ≤ J)
    (hJ : J * r ≤ 100.8 * t) (hr : 690 ≤ r) (tp : 0 < t) (hn : 1000 * t ≤ n0) :
    n0 / (202 * t) ≤ (T - J) / J := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have rp : 0 < r := by linarith
  have h1 : (n0 * J + 202 * t * J) * r ≤ 121.2 * t * n0 := by
    have : J * r * n0 ≤ 100.8 * t * n0 := by nlinarith
    have : 202 * t * (J * r) ≤ 202 * t * (100.8 * t) := by nlinarith
    nlinarith
  have h2 : 133 * t * n0 ≤ 202 * t * T * r := by
    have : 0.66 * n0 * r ≤ (r + 1) * T * r := by nlinarith
    have Tn : 0 ≤ T := by nlinarith
    have : (r + 1) * T * r ≤ (691 / 690) * r * T * r := by
      have := mul_le_mul_of_nonneg_right (show r + 1 ≤ 691 / 690 * r by linarith)
        (show 0 ≤ T * r by positivity)
      linarith
    nlinarith
  nlinarith

theorem exists_setup (h m : ℕ) (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    ∃ σ : Setup, σ.h = h ∧ σ.m = m ∧ σ.F = σ.Ffull := by
  set r := r h m with hr_def
  set n0 := P0 h m with hn0
  have n0_eq : n0 = 2 ^ r := rfl
  have tg := t_gt' hh large
  have tp : 0 < t h m := by linarith
  have rge := r_ge' hh large
  have rle := r_le_t hh large
  have n0ge := P0_ge hh large
  set J := ⌈100 * t h m / r⌉₊ + 1 with hJ
  set w := n0 / J with hw
  let W : ℕ → Finset ℕ := fun i => (Ioc (n0 + i * w) (n0 + (i + 1) * w)).filter Nat.Prime
  have rR : (690:ℝ) ≤ r := by exact_mod_cast rge
  have rpos : (0:ℝ) < r := by linarith
  have J_lo : 100 * t h m / r ≤ J := by
    rw [hJ]; push_cast; linarith [Nat.le_ceil (100 * t h m / r)]
  have J_hi : (J:ℝ) ≤ 100 * t h m / r + 2 := by
    rw [hJ]; push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 100 * t h m / r by positivity)]
  have Jr : (J:ℝ) * r ≤ 100.8 * t h m := by
    have := mul_le_mul_of_nonneg_right J_hi rpos.le
    rw [add_mul, div_mul_cancel₀ _ rpos.ne'] at this
    linarith
  have J1 : 1 ≤ J := by rw [hJ]; omega
  have n0R : (n0:ℝ) = 2 ^ r := by rw [n0_eq]; push_cast; rfl
  have J_le_n0 : J ≤ n0 := by
    have : (J:ℝ) ≤ n0 := by
      have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ r by linarith) (Nat.cast_nonneg (α := ℝ) J)
      linarith
    exact_mod_cast this
  have wpos : 0 < w := Nat.div_pos J_le_n0 (by omega)
  have Jw : J * w ≤ n0 := by rw [hw, mul_comm]; exact Nat.div_mul_le_self _ _
  -- primes outside the windows
  have cover : (Ioc n0 (2 * n0)).filter Nat.Prime ⊆
      ((range J).biUnion W) ∪ Ioc (n0 + J * w) (2 * n0) := by
    intro x hx
    obtain ⟨hx1, px⟩ := mem_filter.1 hx
    rw [mem_Ioc] at hx1
    rw [mem_union]
    by_cases c : x ≤ n0 + J * w
    · left
      rw [mem_biUnion]
      refine ⟨(x - n0 - 1) / w, ?_, ?_⟩
      · rw [mem_range]
        have : (x - n0 - 1) / w * w ≤ x - n0 - 1 := Nat.div_mul_le_self _ _
        by_contra cc
        have : J * w ≤ (x - n0 - 1) / w * w := Nat.mul_le_mul_right _ (by omega)
        omega
      · refine mem_filter.2 ⟨mem_Ioc.2 ⟨?_, ?_⟩, px⟩
        · have : (x - n0 - 1) / w * w ≤ x - n0 - 1 := Nat.div_mul_le_self _ _
          omega
        · have := Nat.lt_div_mul_add (a := x - n0 - 1) wpos
          rw [add_mul, one_mul]
          omega
    · right; rw [mem_Ioc]; omega
  have count : (((Ioc n0 (2 * n0)).filter Nat.Prime).card : ℝ) ≤
      ∑ i ∈ range J, ((W i).card : ℝ) + J := by
    have c1 := card_le_card cover
    have c2 := card_union_le ((range J).biUnion W) (Ioc (n0 + J * w) (2 * n0))
    have c3 := card_biUnion_le (s := range J) (t := W)
    have c4 : (Ioc (n0 + J * w) (2 * n0)).card ≤ J := by
      rw [Nat.card_Ioc]
      have := Nat.lt_div_mul_add (a := n0) (show 0 < J by omega)
      rw [← hw] at this
      have : w * J = J * w := mul_comm _ _
      omega
    have : (((Ioc n0 (2 * n0)).filter Nat.Prime).card) ≤ ∑ i ∈ range J, (W i).card + J := by
      omega
    exact_mod_cast this
  have pc := primes_count r rge
  rw [← n0_eq, ← n0R] at pc
  set T := (((Ioc n0 (2 * n0)).filter Nat.Prime).card : ℝ)
  -- pigeonhole
  obtain ⟨i, hi, big⟩ : ∃ i ∈ range J, (T - J) / J ≤ ((W i).card : ℝ) := by
    apply exists_le_of_sum_le (nonempty_range_iff.mpr (by omega))
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    linarith
  rw [mem_range] at hi
  have wle : (w:ℝ) ≤ n0 * r / (100 * t h m) := by
    have : (w:ℝ) ≤ n0 / J := Nat.cast_div_le
    refine this.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (n0:ℝ) * (100 * t h m) = n0 * r * (100 * t h m / r) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left J_lo (by positivity)
  set b := n0 + (i + 1) * w with hb
  have f_gt : ∀ p ∈ W i, n0 < p := fun p hp => by
    have := (mem_Ioc.1 (mem_filter.1 hp).1).1
    omega
  have f_le : ∀ p ∈ W i, p ≤ b := fun p hp => (mem_Ioc.1 (mem_filter.1 hp).1).2
  have f_ble : b ≤ 2 * n0 := by
    have : (i + 1) * w ≤ J * w := Nat.mul_le_mul_right _ (by omega)
    omega
  have f_lower : ∀ p ∈ W i, (b : ℝ) * (1 - r / (100 * t h m)) ≤ p := fun p hp => by
    have hp1 := (mem_Ioc.1 (mem_filter.1 hp).1).1
    have pN : b ≤ p + w := by
      rw [hb, add_mul, one_mul]; omega
    have pR : (b : ℝ) ≤ p + w := by exact_mod_cast pN
    have bge : (n0:ℝ) ≤ b := by exact_mod_cast (show n0 ≤ b by omega)
    have : (w:ℝ) ≤ b * (r / (100 * t h m)) := by
      refine wle.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bge (by positivity))
        (by positivity)
    rw [mul_sub, mul_one]
    linarith
  have f_card : (n0 : ℝ) / (202 * t h m) ≤ (W i).card :=
    le_trans (window_count pc (by exact_mod_cast J1) Jr rR tp (by linarith)) big
  exact ⟨Setup.mk h m b (W i) hh large (fun p hp => (mem_filter.1 hp).2) f_gt f_le f_ble
    f_lower f_card (FullF h m b) (subset_refl _) (Nat.le_add_right _ _), rfl, rfl, rfl⟩

end Young.Filler
