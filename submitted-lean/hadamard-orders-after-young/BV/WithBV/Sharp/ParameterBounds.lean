/- Source: claude-review-cutoff, ReviewMoments.lean. -/
import WithBV.Sharp.PrimeTriples

open Real Finset Young
namespace ReviewMoments

lemma exists_pow_between (s : ℝ) (hs : 1 ≤ s) : ∃ l : ℕ, s ≤ 2 ^ l ∧ (2 : ℝ) ^ l ≤ 2 * s := by
  set n := ⌊s⌋₊ with hn
  have n1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hs)
  refine ⟨Nat.log 2 n + 1, ?_, ?_⟩
  · have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : s < n + 1 := Nat.lt_floor_add_one s
    have h3 : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3; linarith
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h2 : (n : ℝ) ≤ s := Nat.floor_le (by linarith)
    have h3 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    push_cast at h3; rw [pow_succ]; linarith

lemma exp_lower_aux (a : ℝ) (n : ℕ) (h : (a : ℝ) < 2.7 ^ n) : a < Real.exp n := by
  have he := Real.exp_one_gt_d9
  have : Real.exp 1 ^ n = Real.exp n := by rw [← Real.exp_nat_mul]; norm_num
  rw [← this]
  calc a < 2.7 ^ n := h
    _ ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n

set_option maxHeartbeats 1000000 in
/-- The size conditions of `primeData_of`, from `log p ∈ [10 √λ, λ/20]`,
`λ = log y = exp H`, `H ≥ 10^30`, `2^k ≤ H`. -/
lemma sizes (y : ℝ) (k p : ℕ) (H : ℝ) (hH : (10 : ℝ) ^ 30 ≤ H) (hLe : Real.log y = Real.exp H)
    (y0 : 0 < y) (hk : (2 : ℝ) ^ k ≤ H) (hp0 : 0 < p)
    (hp1 : 10 * Real.sqrt (Real.log y) ≤ Real.log p) (hp2 : Real.log p ≤ Real.log y / 20) :
    ∃ l : ℕ, Real.sqrt (Real.log (y / (1088 * p))) ≤ 2 ^ l ∧
      (2 : ℝ) ^ l ≤ 2 * Real.sqrt (Real.log (y / (1088 * p))) ∧ k ≤ l ∧
      (10 : ℝ) ^ 12 ≤ Real.log (Real.log (Real.exp (Real.sqrt (Real.log (y / (1088 * p)))))) ∧
      Real.exp (10 ^ 12) ≤ y / (1088 * p) / Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) ∧
      ((2 ^ (l + 1) : ℕ) : ℝ) ≤ 5 * Real.sqrt (Real.log (y / (1088 * p) /
        Real.exp (Real.sqrt (Real.log (y / (1088 * p)))))) ∧
      8 * Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) <
        y / (1088 * p) / Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) ∧
      6 * Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) ≤ y / (1088 * p) ∧
      6 * Real.exp (Real.sqrt (Real.log (y / (1088 * p)))) ^ 2 * 2 ^ k ≤ p := by
  set L := Real.log y with hL
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hHpos : 0 < H := by linarith [show (0 : ℝ) < 10 ^ 30 by norm_num]
  have Lpos : 0 < L := by rw [hLe]; exact Real.exp_pos _
  have sL : Real.sqrt L = Real.exp (H / 2) := by rw [hLe, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
  -- H ≤ √L (exp(H/2) ≥ 1 + H/2 ... use exp x ≥ x^2/2)
  have hHs : H ≤ Real.sqrt L := by
    rw [sL]
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ H / 2 by positivity)
    nlinarith
  have hHs2 : 2 * H ≤ Real.sqrt L := by
    rw [sL]
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ H / 2 by positivity)
    nlinarith
  have sLbig : (10 : ℝ) ^ 30 ≤ Real.sqrt L := le_trans hH hHs
  have sL2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt Lpos.le
  -- log Z
  set Z := y / (1088 * p) with hZ
  have Z0 : 0 < Z := by positivity
  have hlogZ : Real.log Z = L - Real.log 1088 - Real.log p := by
    rw [hZ, Real.log_div y0.ne' (by positivity), Real.log_mul (by norm_num) p0.ne', hL]; ring
  have l1088 : Real.log 1088 < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact exp_lower_aux 1088 8 (by norm_num)
  have l1088p : 0 < Real.log 1088 := Real.log_pos (by norm_num)
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp0)
  have Lbig : (10 : ℝ) ^ 60 ≤ L := by nlinarith
  have hZlow : 0.9 * L ≤ Real.log Z := by rw [hlogZ]; nlinarith
  have hZup : Real.log Z ≤ L := by rw [hlogZ]; nlinarith
  have lZpos : 0 < Real.log Z := by nlinarith
  set s := Real.sqrt (Real.log Z) with hs
  have s2 : s ^ 2 = Real.log Z := Real.sq_sqrt lZpos.le
  have slow : 0.9 * Real.sqrt L ≤ s := by
    rw [hs, Real.le_sqrt (by positivity) lZpos.le]; nlinarith
  have sup : s ≤ Real.sqrt L := Real.sqrt_le_sqrt hZup
  have sbig : (10 : ℝ) ^ 29 ≤ s := by nlinarith
  obtain ⟨l, hl1, hl2⟩ := exists_pow_between s (by nlinarith)
  have hZe : Z = Real.exp (s ^ 2) := by rw [s2, Real.exp_log Z0]
  have hZY : Z / Real.exp s = Real.exp (s ^ 2 - s) := by
    rw [hZe, Real.exp_sub]
  have hlogZY : Real.log (Z / Real.exp s) = s ^ 2 - s := by rw [hZY, Real.log_exp]
  refine ⟨l, hl1, hl2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ k ≤ 2 ^ l := by linarith [hk, hHs2, slow, hl1]
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
  · rw [Real.log_exp]
    -- log s ≥ log(0.9 exp(H/2)) = H/2 + log 0.9
    have h1 : 0.9 * Real.exp (H / 2) ≤ s := by rw [← sL]; exact slow
    have h2 : Real.exp (H / 2 - 1) ≤ 0.9 * Real.exp (H / 2) := by
      rw [Real.exp_sub]
      have he : (1 : ℝ) ≤ 0.9 * Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      rw [div_le_iff₀ (Real.exp_pos 1)]
      have := mul_le_mul_of_nonneg_left he (Real.exp_pos (H / 2)).le
      linarith
    have spos : 0 < s := by linarith
    have h3 : H / 2 - 1 ≤ Real.log s := by
      rw [← Real.exp_le_exp, Real.exp_log spos]; linarith
    linarith
  · rw [hZY, Real.exp_le_exp]; nlinarith
  · rw [hlogZY]; push_cast
    rw [show (2 : ℝ) ^ (l + 1) = 2 * 2 ^ l by ring]
    have h4 : 2 * 2 ^ l ≤ 4 * s := by linarith
    have : 4 * s ≤ 5 * Real.sqrt (s ^ 2 - s) := by
      rw [show 5 * Real.sqrt (s ^ 2 - s) = Real.sqrt (25 * (s ^ 2 - s)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      rw [Real.le_sqrt (by positivity) (by nlinarith)]; nlinarith
    linarith
  · rw [hZY]
    have : 8 * Real.exp s < Real.exp (3 + s) := by
      rw [Real.exp_add]
      have := exp_lower_aux 8 3 (by norm_num)
      push_cast at this
      nlinarith [Real.exp_pos s]
    calc 8 * Real.exp s < Real.exp (3 + s) := this
      _ ≤ Real.exp (s ^ 2 - s) := Real.exp_le_exp.mpr (by nlinarith)
  · rw [hZe]
    have h6 := exp_lower_aux 6 2 (by norm_num)
    push_cast at h6
    calc 6 * Real.exp s ≤ Real.exp 2 * Real.exp s := by nlinarith [Real.exp_pos s]
      _ = Real.exp (2 + s) := (Real.exp_add 2 s).symm
      _ ≤ Real.exp (s ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  · -- 6 e^{2s} 2^k ≤ 6 e^{2s} H ≤ e^{2 + 3√L} ≤ e^{10 √L} ≤ p
    have h6 := exp_lower_aux 6 2 (by norm_num)
    push_cast at h6
    have hHe : H ≤ Real.exp (Real.sqrt L) := by
      have := Real.add_one_le_exp (Real.sqrt L); linarith
    have hp : Real.exp (10 * Real.sqrt L) ≤ p := by
      rw [← Real.exp_log p0]; exact Real.exp_le_exp.mpr hp1
    calc 6 * Real.exp s ^ 2 * 2 ^ k ≤ Real.exp 2 * Real.exp (2 * s) * Real.exp (Real.sqrt L) := by
          rw [show Real.exp s ^ 2 = Real.exp (2 * s) by rw [← Real.exp_nat_mul]; norm_num]
          have := Real.exp_pos (2 * s)
          have hk' : (2 : ℝ) ^ k ≤ Real.exp (Real.sqrt L) := hk.trans hHe
          nlinarith [mul_le_mul (le_of_lt h6) hk' (by positivity) (by positivity)]
      _ = Real.exp (2 + 2 * s + Real.sqrt L) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (10 * Real.sqrt L) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ p := hp


/-- One dyadic interval of primes `≡ 1 (mod 2^(k+2))` contributes at least
`.495/(2^(k+1) j log 2)` to the reciprocal sum. -/
lemma recip_dyadic (bmor : BMOR12) (k j : ℕ) (hV : Real.exp (10 ^ 12) ≤ (2 : ℝ) ^ j)
    (hk : ((2 ^ (k + 2) : ℕ) : ℝ) ≤ 5 * Real.sqrt (Real.log ((2 : ℝ) ^ j))) :
    0.495 / (2 ^ (k + 1) * (j * Real.log 2)) ≤
      ∑ p ∈ progPrimes ((2 : ℝ) ^ j) (2 ^ (k + 2)) 1, 1 / (p : ℝ) := by
  have V0 : (0 : ℝ) < 2 ^ j := by positivity
  have hc := progression_lower bmor ((2 : ℝ) ^ j) hV (2 ^ (k + 2)) 1
    (by calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega))
    hk (Nat.coprime_one_left _)
  have htot : (Nat.totient (2 ^ (k + 2)) : ℝ) = 2 ^ (k + 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; push_cast; ring
  rw [htot, Real.log_pow] at hc
  have each : ∀ p ∈ progPrimes ((2 : ℝ) ^ j) (2 ^ (k + 2)) 1, 1 / (2 * (2 : ℝ) ^ j) ≤ 1 / (p : ℝ) := by
    intro p hp
    simp only [progPrimes, mem_filter, mem_Ioc] at hp
    have p0 : (0 : ℝ) < p := by exact_mod_cast hp.2.1.pos
    apply one_div_le_one_div_of_le p0
    have : (p : ℝ) ≤ ⌊2 * (2 : ℝ) ^ j⌋₊ := by exact_mod_cast hp.1.2
    exact this.trans (Nat.floor_le (by positivity))
  have hsum := Finset.card_nsmul_le_sum _ _ _ each
  rw [nsmul_eq_mul] at hsum
  have hj : (0 : ℝ) < j := by
    by_contra hc0; push_neg at hc0
    have : (j : ℝ) = 0 := le_antisymm hc0 (Nat.cast_nonneg _)
    have hj0 : j = 0 := by exact_mod_cast this
    rw [hj0, pow_zero] at hV
    have : (1 : ℝ) < Real.exp (10 ^ 12) := by
      have := Real.add_one_le_exp ((10 : ℝ) ^ 12); linarith
    linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc 0.495 / (2 ^ (k + 1) * (j * Real.log 2))
      = 0.99 * 2 ^ j / (2 ^ (k + 1) * (j * Real.log 2)) * (1 / (2 * (2 : ℝ) ^ j)) := by
        field_simp; norm_num
    _ ≤ (progPrimes ((2 : ℝ) ^ j) (2 ^ (k + 2)) 1).card * (1 / (2 * (2 : ℝ) ^ j)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        convert hc using 2
    _ ≤ _ := hsum


lemma floor_two_pow (j : ℕ) : ⌊(2 : ℝ) ^ j⌋₊ = 2 ^ j := by
  rw [show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]

lemma floor_two_pow' (j : ℕ) : ⌊2 * (2 : ℝ) ^ j⌋₊ = 2 ^ (j + 1) := by
  rw [show 2 * (2 : ℝ) ^ j = ((2 ^ (j + 1) : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]

lemma mem_prog {j m a p : ℕ} (hp : p ∈ progPrimes ((2 : ℝ) ^ j) m a) :
    2 ^ j < p ∧ p ≤ 2 ^ (j + 1) ∧ p.Prime ∧ p % m = a % m := by
  simp only [progPrimes, mem_filter, mem_Ioc, floor_two_pow, floor_two_pow'] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

end ReviewMoments
