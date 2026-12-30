/- Source: claude-review-cutoff, ReviewSieve.lean. -/
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The sieve denominator of smaller-full.tex (B1) (claude-review-cutoff)

For the large sieve with `ω(p) = j` excluded classes at primes `5 ≤ p ≤ Q`
not dividing `K` (and none elsewhere),
  J = Σ_{q ≤ Q squarefree} Π_{p | q} ω(p)/(p - ω(p)) ≥ (log Q)^j / (j! 3^j F(K)^j),
`F(K) = Π_{p | K, p ≥ 5} p/(p-1)`, for `j = 1, 2`.

Part I: `Σ_{n ≤ Q} τ_j(n)/n ≥ (log Q)^j/j!`.
-/

open Real Finset

namespace ReviewSieve

/-- `H_Q ≥ log(Q+1) + 0.3` (Euler-Mascheroni sequence is increasing, value
`1 - log 2` at 1). -/
lemma harmonic_lower (Q : ℕ) (hQ : 1 ≤ Q) : Real.log (Q + 1) + 0.3 ≤ harmonic Q := by
  have h1 : eulerMascheroniSeq 1 ≤ eulerMascheroniSeq Q :=
    strictMono_eulerMascheroniSeq.monotone hQ
  have h2 : eulerMascheroniSeq 1 = 1 - Real.log 2 := by
    simp [eulerMascheroniSeq, harmonic]; norm_num
  have h3 : Real.log 2 < 0.6932 := by have := Real.log_two_lt_d9; linarith
  rw [h2] at h1
  unfold eulerMascheroniSeq at h1
  push_cast at h1
  linarith

lemma harmonic_sum (Q : ℕ) : (harmonic Q : ℝ) = ∑ n ∈ Icc 1 Q, 1 / (n : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]

/-- `1/b ≤ log b - log (b-1)` for `b ≥ 2`. -/
lemma inv_le_log_step (b : ℕ) (hb : 2 ≤ b) :
    1 / (b : ℝ) ≤ Real.log b - Real.log (b - 1) := by
  have b1 : (1 : ℝ) < b := by exact_mod_cast hb
  rw [← Real.log_div (by linarith) (by linarith)]
  have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < b / (b - 1) by
    apply div_pos <;> linarith)
  have e : 1 - (b / (b - 1 : ℝ))⁻¹ = 1 / b := by field_simp; ring
  linarith

/-- `Σ_{a < b ≤ Q} 1/b ≤ log Q - log a`. -/
lemma tail_le_log (a Q : ℕ) (ha : 1 ≤ a) (haQ : a ≤ Q) :
    ∑ b ∈ Ioc a Q, 1 / (b : ℝ) ≤ Real.log Q - Real.log a := by
  induction Q, haQ using Nat.le_induction with
  | base => simp
  | succ Q hQ ih =>
    rw [show Ioc a (Q + 1) = insert (Q + 1) (Ioc a Q) by
      ext x; simp only [mem_Ioc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have := inv_le_log_step (Q + 1) (by omega)
    push_cast at this ⊢
    simp only [add_sub_cancel_right] at this
    linarith

/-- Part I, `j = 1`. -/
theorem harmonic_ge_log (Q : ℕ) (hQ : 1 ≤ Q) : Real.log Q ≤ ∑ n ∈ Icc 1 Q, 1 / (n : ℝ) := by
  rw [← harmonic_sum]
  have := harmonic_lower Q hQ
  have : Real.log Q ≤ Real.log (Q + 1) := Real.log_le_log (by exact_mod_cast hQ) (by linarith)
  linarith

lemma Icc_succ (Q : ℕ) : Icc 1 (Q + 1) = insert (Q + 1) (Icc 1 Q) := by
  ext x; simp only [mem_Icc, mem_insert]; omega

/-- `Σ_{a ≤ Q} 1/a² ≤ 2`. -/
lemma sum_inv_sq_le (Q : ℕ) (hQ : 1 ≤ Q) : ∑ a ∈ Icc 1 Q, 1 / (a : ℝ) ^ 2 ≤ 2 - 1 / (Q : ℝ) := by
  induction Q, hQ using Nat.le_induction with
  | base => norm_num
  | succ Q hQ ih =>
    rw [Icc_succ, sum_insert (by simp)]
    push_cast
    have q0 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have h : 1 / ((Q : ℝ) + 1) ^ 2 ≤ 1 / (Q : ℝ) - 1 / ((Q : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `(Σ x_a)² = Σ x_a² + 2 Σ_{a < b} x_a x_b` on `Icc 1 Q`. -/
lemma sq_sum_split (Q : ℕ) (x : ℕ → ℝ) :
    (∑ a ∈ Icc 1 Q, x a) ^ 2 = ∑ a ∈ Icc 1 Q, x a ^ 2 + 2 * ∑ a ∈ Icc 1 Q, ∑ b ∈ Ioc a Q, x a * x b := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hn : Q + 1 ∉ Icc 1 Q := by simp
    have hsplit : ∀ a ∈ Icc 1 Q, ∑ b ∈ Ioc a (Q + 1), x a * x b
        = ∑ b ∈ Ioc a Q, x a * x b + x a * x (Q + 1) := by
      intro a ha
      simp only [mem_Icc] at ha
      rw [show Ioc a (Q + 1) = insert (Q + 1) (Ioc a Q) by ext y; simp only [mem_Ioc, mem_insert]; omega,
        sum_insert (by simp)]
      ring
    have hI : Ioc (Q + 1) (Q + 1) = ∅ := by simp
    rw [Icc_succ, sum_insert hn, sum_insert hn, sum_insert hn, hI, sum_empty, zero_add,
      sum_congr rfl hsplit, sum_add_distrib, ← sum_mul]
    rw [add_sq, ih]
    ring

/-- `Σ_{n ≤ Q} τ(n)/n ≥ Σ_{a ≤ Q} (1/a) H(⌊Q/a⌋)`. -/
lemma tau_sum_ge_double (Q : ℕ) :
    ∑ a ∈ Icc 1 Q, ∑ c ∈ Icc 1 (Q / a), 1 / ((a : ℝ) * c) ≤
      ∑ n ∈ Icc 1 Q, (n.divisors.card : ℝ) / n := by
  set P := ((Icc 1 Q) ×ˢ (Icc 1 Q)).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ Q)
  have e1 : ∑ a ∈ Icc 1 Q, ∑ c ∈ Icc 1 (Q / a), 1 / ((a : ℝ) * c)
      = ∑ x ∈ P, 1 / ((x.1 : ℝ) * x.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply sum_congr rfl; intro a ha
    simp only [mem_Icc] at ha
    rw [← Finset.sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext c; simp only [mem_Icc, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have := (Nat.le_div_iff_mul_le (by omega)).mp h2
      refine ⟨⟨h1, ?_⟩, by linarith⟩
      nlinarith
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
  rw [e1]
  have hmap : ∀ x ∈ P, x.1 * x.2 ∈ Icc 1 Q := by
    intro x hx
    simp only [P, mem_filter, mem_product, mem_Icc] at hx
    simp only [mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hx.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum; intro n hn
  simp only [mem_Icc] at hn
  have hfib : ∀ x ∈ P.filter (fun x => x.1 * x.2 = n), 1 / ((x.1 : ℝ) * x.2) = 1 / (n : ℝ) := by
    intro x hx
    simp only [mem_filter] at hx
    rw [← hx.2]; push_cast; ring
  rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul, mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (P.filter (fun x => x.1 * x.2 = n)).card ≤ n.divisors.card := by
    apply card_le_card_of_injOn (fun x => x.1)
    · intro x hx
      simp only [mem_coe, mem_filter] at hx
      simp only [mem_coe, Nat.mem_divisors]
      exact ⟨⟨x.2, hx.2.symm⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_filter, P, mem_product, mem_Icc] at hx hy
      have h1 : x.1 * x.2 = y.1 * y.2 := by rw [hx.2, hy.2]
      simp only at hxy
      rw [hxy] at h1
      have := Nat.eq_of_mul_eq_mul_left (by omega) h1
      exact Prod.ext hxy this
  exact_mod_cast this

/-- Part I, `j = 2`: `Σ_{n ≤ Q} τ(n)/n ≥ (log Q)²/2` for `Q ≥ 30`. -/
theorem tau_sum_ge (Q : ℕ) (hQ : 30 ≤ Q) :
    Real.log Q ^ 2 / 2 ≤ ∑ n ∈ Icc 1 Q, (n.divisors.card : ℝ) / n := by
  refine le_trans ?_ (tau_sum_ge_double Q)
  -- inner sums: H(⌊Q/a⌋) ≥ log(Q/a) ≥ Σ_{a<b≤Q} 1/b
  have inner : ∀ a ∈ Icc 1 Q, ∑ b ∈ Ioc a Q, 1 / (a : ℝ) * (1 / b) ≤
      ∑ c ∈ Icc 1 (Q / a), 1 / ((a : ℝ) * c) := by
    intro a ha
    simp only [mem_Icc] at ha
    have a0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    rw [← mul_sum]
    have e : ∑ c ∈ Icc 1 (Q / a), 1 / ((a : ℝ) * c) = 1 / a * ∑ c ∈ Icc 1 (Q / a), 1 / (c : ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intro c _; exact (one_div_mul_one_div _ _).symm
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have t := tail_le_log a Q ha.1 ha.2
    have hfl : (Q : ℝ) / a < (Q / a : ℕ) + 1 := by
      have := Nat.lt_div_mul_add (a := Q) (b := a) (by omega)
      rw [div_lt_iff₀ a0]
      have : (Q : ℝ) < ((Q / a) * a + a : ℕ) := by exact_mod_cast this
      push_cast at this; linarith
    have hl : Real.log Q - Real.log a ≤ Real.log ((Q / a : ℕ) + 1) := by
      have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
      rw [← Real.log_div hQ0.ne' a0.ne']
      exact Real.log_le_log (by positivity) hfl.le
    have hh := harmonic_lower (Q / a) (Nat.one_le_iff_ne_zero.mpr (by
      have := Nat.div_pos ha.2 (by omega : 0 < a); omega))
    rw [harmonic_sum] at hh
    linarith
  refine le_trans ?_ (sum_le_sum inner)
  -- (log Q)²/2 ≤ Σ_{a<b≤Q} 1/(ab) = (H² - Σ 1/a²)/2
  have h2 := sq_sum_split Q (fun a => 1 / (a : ℝ))
  have hsq := sum_inv_sq_le Q (by omega)
  have hH := harmonic_lower Q (by omega)
  rw [harmonic_sum] at hH
  have hlog : Real.log Q ≤ Real.log (Q + 1) := Real.log_le_log (by positivity) (by linarith)
  have hlog3 : 3.2 ≤ Real.log Q := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    have h := Real.exp_one_lt_d9
    have h1 : Real.exp 3.2 ≤ Real.exp 1 ^ 3 * Real.exp 0.2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h2 : Real.exp 0.2 ≤ 1.25 := by
      have := Real.exp_bound' (x := 0.2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have : (30 : ℝ) ≤ Q := by exact_mod_cast hQ
    have h3 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 3
    have h4 := mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
    have h5 : (2.7182818286 : ℝ) ^ 3 * 1.25 ≤ 26 := by norm_num
    linarith
  simp only [one_div_pow] at h2
  have hsplit : ∑ a ∈ Icc 1 Q, ∑ b ∈ Ioc a Q, 1 / (a : ℝ) * (1 / b) =
      ((∑ a ∈ Icc 1 Q, 1 / (a : ℝ)) ^ 2 - ∑ a ∈ Icc 1 Q, 1 / (a : ℝ) ^ 2) / 2 := by
    rw [h2]; simp only [one_div]; ring
  rw [hsplit]
  have hQ1 : (0 : ℝ) < 1 / (Q : ℝ) := by
    have : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    positivity
  have hHL : Real.log Q + 0.3 ≤ ∑ a ∈ Icc 1 Q, 1 / (a : ℝ) := by linarith
  have hsq2 : (Real.log Q + 0.3) ^ 2 ≤ (∑ a ∈ Icc 1 Q, 1 / (a : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hHL 2
  nlinarith

/-! ## Part II: removing the primes of `6K` -/

/-- `f_j(n) = τ(n)^(j-1)/n`. -/
noncomputable def fj (j n : ℕ) : ℝ := ((n.divisors.card : ℕ) : ℝ) ^ (j - 1) / n

lemma fj_one (j : ℕ) : fj j 1 = 1 := by simp [fj]

lemma fj_zero (j : ℕ) : fj j 0 = 0 := by simp [fj]

lemma fj_nonneg (j n : ℕ) : 0 ≤ fj j n := by unfold fj; positivity

lemma fj_mul (j : ℕ) {m n : ℕ} (h : Nat.Coprime m n) : fj j (m * n) = fj j m * fj j n := by
  unfold fj
  rw [Nat.Coprime.card_divisors_mul h]; push_cast
  rw [mul_pow]
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  field_simp

lemma fj_submul (j : ℕ) (m n : ℕ) : fj j (m * n) ≤ fj j m * fj j n := by
  unfold fj
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  have hc : (m * n).divisors.card ≤ m.divisors.card * n.divisors.card := by
    rw [Nat.divisors_mul]; exact Finset.card_mul_le
  have hc' : ((m * n).divisors.card : ℝ) ≤ (m.divisors.card : ℝ) * n.divisors.card := by
    exact_mod_cast hc
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) hc' (j - 1)
  rw [mul_pow] at this
  push_cast
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_right this (by positivity)

lemma fj_prime_pow (j : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fj j (p ^ k) = ((k : ℝ) + 1) ^ (j - 1) * (1 / (p : ℝ)) ^ k := by
  unfold fj
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  push_cast; rw [one_div_pow]; ring

/-- Local factor: `Σ_k f_j(p^k) = (p/(p-1))^j` for `j = 1, 2`. -/
lemma local_fj (j : ℕ) (hj : j = 1 ∨ j = 2) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k => fj j (p ^ k)) (((p : ℝ) / (p - 1)) ^ j) := by
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have x0 : (0 : ℝ) ≤ 1 / p := by positivity
  have x1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hx : (p : ℝ) / (p - 1) = (1 - 1 / (p : ℝ))⁻¹ := by field_simp
  have e : (fun k : ℕ => fj j (p ^ k)) = fun k : ℕ => ((k : ℝ) + 1) ^ (j - 1) * (1 / (p : ℝ)) ^ k := by
    funext k; exact fj_prime_pow j hp k
  rw [e, hx]
  rcases hj with rfl | rfl
  · simp only [Nat.sub_self, pow_zero, one_mul, pow_one]
    exact hasSum_geometric_of_lt_one x0 x1
  · have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / (p : ℝ)) (by
      rw [Real.norm_eq_abs, abs_of_nonneg x0]; exact x1)
    have h2 := hasSum_geometric_of_lt_one x0 x1
    have h3 := h1.add h2
    have e2 : (fun k : ℕ => ((k : ℝ) + 1) ^ (2 - 1) * (1 / (p : ℝ)) ^ k)
        = fun k : ℕ => (k : ℝ) * (1 / (p : ℝ)) ^ k + (1 / (p : ℝ)) ^ k := by
      funext k; ring
    have e3 : ((1 - 1 / (p : ℝ))⁻¹) ^ 2 = 1 / (p : ℝ) / (1 - 1 / p) ^ 2 + (1 - 1 / (p : ℝ))⁻¹ := by
      have : (1 : ℝ) - 1 / p ≠ 0 := by linarith
      field_simp; ring
    rw [e2, e3]; exact h3

lemma summable_local_fj (j : ℕ) (hj : j = 1 ∨ j = 2) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖fj j (p ^ k)‖) := by
  simpa [Real.norm_eq_abs, abs_of_nonneg (fj_nonneg _ _)] using (local_fj j hj hp).summable

/-- Euler product over the numbers factored by a finite set of primes. -/
lemma factored_fj (j : ℕ) (hj : j = 1 ∨ j = 2) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    HasSum (fun m : Nat.factoredNumbers B => fj j m) (∏ p ∈ B, ((p : ℝ) / (p - 1)) ^ j) := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (fj_one j) (fun h => fj_mul j h) (fun hp => summable_local_fj j hj hp) B).2
  rw [Finset.filter_true_of_mem hB] at h
  have e : ∏ p ∈ B, ∑' k : ℕ, fj j (p ^ k) = ∏ p ∈ B, ((p : ℝ) / (p - 1)) ^ j :=
    Finset.prod_congr rfl (fun p hp => (local_fj j hj (hB p hp)).tsum_eq)
  rw [e] at h; exact h

lemma finite_le_factored (j : ℕ) (hj : j = 1 ∨ j = 2) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a ∈ Nat.factoredNumbers B) :
    ∑ a ∈ A, fj j a ≤ ∏ p ∈ B, ((p : ℝ) / (p - 1)) ^ j := by
  have hs := factored_fj j hj B hB
  rw [← hs.tsum_eq]
  have e : ∑ a ∈ A, fj j a = ∑ m ∈ A.subtype (· ∈ Nat.factoredNumbers B), fj j m := by
    rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem hA]
  rw [e]
  exact hs.summable.sum_le_tsum _ (fun i _ => fj_nonneg j i)


/-- The `B`-part of `n`: `gcd(n, (Π B)^n)`. -/
def bpart (B : Finset ℕ) (n : ℕ) : ℕ := Nat.gcd n ((∏ p ∈ B, p) ^ n)

lemma bpart_dvd (B : Finset ℕ) (n : ℕ) : bpart B n ∣ n := Nat.gcd_dvd_left _ _

lemma bpart_primes (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (n : ℕ) :
    ∀ p ∈ (bpart B n).primeFactors, p ∈ B := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : p ∣ (∏ q ∈ B, q) ^ n := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
  have h2 : p ∣ ∏ q ∈ B, q := hpp.dvd_of_dvd_pow h1
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h2
  rwa [(Nat.prime_dvd_prime_iff_eq hpp (hB q hq)).mp hpq]

lemma cofactor_primes (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∀ p ∈ (n / bpart B n).primeFactors, p ∉ B := by
  intro p hp hpB
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n / bpart B n := Nat.dvd_of_mem_primeFactors hp
  set v := n.factorization p
  have hv : p ^ v ∣ n := Nat.ordProj_dvd n p
  have hvle : v ≤ n := by
    have := Nat.lt_pow_self (n := v) hpp.one_lt
    have h2 : p ^ v ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hv
    omega
  have hvB : p ^ v ∣ (∏ q ∈ B, q) ^ n :=
    (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hpB) v).trans (pow_dvd_pow _ hvle)
  have hvg : p ^ v ∣ bpart B n := Nat.dvd_gcd hv hvB
  have hsplit : n = bpart B n * (n / bpart B n) := (Nat.mul_div_cancel' (bpart_dvd B n)).symm
  have : p ^ (v + 1) ∣ n := by
    rw [hsplit, pow_succ]; exact Nat.mul_dvd_mul hvg hpd
  exact Nat.pow_succ_factorization_not_dvd hn hpp this

lemma bpart_coprime (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (n : ℕ) (hn : n ≠ 0) :
    Nat.Coprime (bpart B n) (n / bpart B n) := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.coprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hg0 : bpart B n ≠ 0 := by
    intro h; unfold bpart at h; rw [Nat.gcd_eq_zero_iff] at h; exact hn h.1
  have hc0 : n / bpart B n ≠ 0 := by
    intro h
    have := (Nat.mul_div_cancel' (bpart_dvd B n)).symm
    rw [h, mul_zero] at this; exact hn this
  have a := bpart_primes B hB n p (Nat.mem_primeFactors.mpr ⟨hp, h1, hg0⟩)
  exact cofactor_primes B hB n hn p (Nat.mem_primeFactors.mpr ⟨hp, h2, hc0⟩) a

/-- Part II: `Σ_{n ≤ Q} f_j(n) ≤ (Π_{p ∈ B} (p/(p-1))^j) Σ_{n ≤ Q, B-free} f_j(n)`. -/
theorem partII (j : ℕ) (hj : j = 1 ∨ j = 2) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (Q : ℕ) :
    ∑ n ∈ Icc 1 Q, fj j n ≤ (∏ p ∈ B, ((p : ℝ) / (p - 1)) ^ j) *
      ∑ n ∈ (Icc 1 Q).filter (fun n => ∀ p ∈ n.primeFactors, p ∉ B), fj j n := by
  set Good := (Icc 1 Q).filter (fun n => ∀ p ∈ n.primeFactors, p ∉ B)
  have hsplit : ∀ n ∈ Icc 1 Q, fj j n = fj j (bpart B n) * fj j (n / bpart B n) := by
    intro n hn
    simp only [mem_Icc] at hn
    rw [← fj_mul j (bpart_coprime B hB n (by omega)), Nat.mul_div_cancel' (bpart_dvd B n)]
  rw [sum_congr rfl hsplit]
  set A := (Icc 1 Q).image (bpart B)
  have hmap : ∀ n ∈ Icc 1 Q, bpart B n ∈ A := fun n hn => mem_image_of_mem _ hn
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have fiber : ∀ a ∈ A, ∑ n ∈ (Icc 1 Q).filter (fun n => bpart B n = a),
      fj j (bpart B n) * fj j (n / bpart B n) ≤ fj j a * ∑ n ∈ Good, fj j n := by
    intro a _
    have e : ∀ n ∈ (Icc 1 Q).filter (fun n => bpart B n = a),
        fj j (bpart B n) * fj j (n / bpart B n) = fj j a * fj j (n / a) := by
      intro n hn; simp only [mem_filter] at hn; rw [hn.2]
    rw [sum_congr rfl e, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (fj_nonneg _ _)
    -- n ↦ n / a injects the fiber into Good
    rw [← Finset.sum_image (f := fun m => fj j m) (g := fun n => n / a) (by
      intro n hn m hm hnm
      simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hn hm
      have h1 := Nat.mul_div_cancel' (hn.2 ▸ bpart_dvd B n)
      have h2 := Nat.mul_div_cancel' (hm.2 ▸ bpart_dvd B m)
      simp only at hnm
      rw [← h1, ← h2, hnm])]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      simp only [mem_image, mem_filter, mem_Icc] at hb
      obtain ⟨n, ⟨⟨hn1, hnQ⟩, hna⟩, rfl⟩ := hb
      simp only [Good, mem_filter, mem_Icc]
      have hn0 : n ≠ 0 := by omega
      have hdiv := Nat.mul_div_cancel' (hna ▸ bpart_dvd B n)
      have hpos : 0 < n / a := by
        rcases Nat.eq_zero_or_pos (n / a) with h | h
        · rw [h, mul_zero] at hdiv; omega
        · exact h
      refine ⟨⟨hpos, (Nat.div_le_self n a).trans hnQ⟩, ?_⟩
      rw [← hna]; exact cofactor_primes B hB n hn0
    · intro b _ _; exact fj_nonneg _ _
  calc ∑ a ∈ A, ∑ n ∈ (Icc 1 Q).filter (fun n => bpart B n = a),
          fj j (bpart B n) * fj j (n / bpart B n)
      ≤ ∑ a ∈ A, fj j a * ∑ n ∈ Good, fj j n := sum_le_sum fiber
    _ = (∑ a ∈ A, fj j a) * ∑ n ∈ Good, fj j n := by rw [sum_mul]
    _ ≤ (∏ p ∈ B, ((p : ℝ) / (p - 1)) ^ j) * ∑ n ∈ Good, fj j n := by
        apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => fj_nonneg _ _))
        apply finite_le_factored j hj B hB A
        intro a ha
        simp only [A, mem_image, mem_Icc] at ha
        obtain ⟨n, ⟨hn1, -⟩, rfl⟩ := ha
        rw [Nat.mem_factoredNumbers']
        intro p hp hpd
        have hg0 : bpart B n ≠ 0 := by
          intro h; unfold bpart at h; rw [Nat.gcd_eq_zero_iff] at h; omega
        exact bpart_primes B hB n p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hg0⟩)


/-! ## Part III: grouping by the radical -/

lemma sqfree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  have hx1 : x ∣ ∏ p ∈ S, p := (dvd_mul_right x x).trans hdvd
  obtain ⟨q, hq, hxq⟩ := (Prime.dvd_finsetProd_iff hx.prime _).mp hx1
  have hxS : x ∈ S := by rwa [(Nat.prime_dvd_prime_iff_eq hx (hS q hq)).mp hxq]
  rw [← Finset.mul_prod_erase S (fun p => p) hxS] at hdvd
  have h2 : x ∣ ∏ p ∈ S.erase x, p := Nat.dvd_of_mul_dvd_mul_left hx.pos hdvd
  obtain ⟨r, hr, hxr⟩ := (Prime.dvd_finsetProd_iff hx.prime _).mp h2
  have : x = r := (Nat.prime_dvd_prime_iff_eq hx (hS r (Finset.mem_of_mem_erase hr))).mp hxr
  exact (Finset.ne_of_mem_erase hr) this.symm

lemma fj_prod_primes (j : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    fj j (∏ p ∈ S, p) = ∏ p ∈ S, fj j p := by
  induction S using Finset.induction_on with
  | empty => simp [fj_one]
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ S, p) := by
      apply Nat.Coprime.prod_right; intro p hp
      exact (Nat.coprime_primes (hS a (mem_insert_self a S)) (hS p (mem_insert_of_mem hp))).mpr
        (fun h => ha (h ▸ hp))
    rw [fj_mul j hcop, ih (fun p hp => hS p (mem_insert_of_mem hp))]

/-- Part III: `Σ_{b ≤ Q, B-free} f_j(b) ≤ Σ_{q ≤ Q squarefree B-free} Π_{p | q} j/(p-j)`,
when every prime outside `B` is at least 5. -/
theorem partIII (j : ℕ) (hj : j = 1 ∨ j = 2) (B : Finset ℕ)
    (hB5 : ∀ p, p.Prime → p ∉ B → 5 ≤ p) (Q : ℕ) :
    ∑ n ∈ (Icc 1 Q).filter (fun n => ∀ p ∈ n.primeFactors, p ∉ B), fj j n ≤
      ∑ q ∈ (Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, p ∉ B),
        ∏ p ∈ q.primeFactors, ((j : ℝ) / (p - j)) := by
  set Good := (Icc 1 Q).filter (fun n => ∀ p ∈ n.primeFactors, p ∉ B)
  set Sq := (Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, p ∉ B)
  set rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have radpf : ∀ n, (rad n).primeFactors = n.primeFactors :=
    fun n => Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hmap : ∀ n ∈ Good, rad n ∈ Sq := by
    intro n hn
    simp only [Good, mem_filter, mem_Icc] at hn
    simp only [Sq, mem_filter, mem_Icc]
    have hd : rad n ∣ n := Nat.prod_primeFactors_dvd n
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (fun h => by
        rw [h] at hd; have := Nat.eq_zero_of_zero_dvd hd; omega),
      (Nat.le_of_dvd (by omega) hd).trans hn.1.2⟩,
      sqfree_prod_primes _ (fun p hp => Nat.prime_of_mem_primeFactors hp), ?_⟩
    rw [radpf]; exact hn.2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro q hq
  simp only [Sq, mem_filter, mem_Icc] at hq
  obtain ⟨⟨hq1, -⟩, hsq, hqB⟩ := hq
  have hqp : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  -- fiber bound: f(b) ≤ f(q) f(b/q), and b/q is factored by q's primes
  have step : ∑ n ∈ Good.filter (fun n => rad n = q), fj j n ≤
      fj j q * ∏ p ∈ q.primeFactors, ((p : ℝ) / (p - 1)) ^ j := by
    have e1 : ∀ n ∈ Good.filter (fun n => rad n = q), fj j n ≤ fj j q * fj j (n / q) := by
      intro n hn
      simp only [mem_filter] at hn
      have hd : q ∣ n := hn.2 ▸ Nat.prod_primeFactors_dvd n
      calc fj j n = fj j (q * (n / q)) := by rw [Nat.mul_div_cancel' hd]
        _ ≤ fj j q * fj j (n / q) := fj_submul j q (n / q)
    refine (sum_le_sum e1).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (fj_nonneg _ _)
    rw [← Finset.sum_image (f := fun m => fj j m) (g := fun n => n / q) (by
      intro n hn m hm hnm
      simp only [coe_filter, Set.mem_ofPred_eq] at hn hm
      have hn' := hn.2; have hm' := hm.2
      have hdn : q ∣ n := hn' ▸ Nat.prod_primeFactors_dvd n
      have hdm : q ∣ m := hm' ▸ Nat.prod_primeFactors_dvd m
      simp only at hnm
      rw [← Nat.mul_div_cancel' hdn, ← Nat.mul_div_cancel' hdm, hnm])]
    apply finite_le_factored j hj q.primeFactors hqp
    intro m hm
    simp only [mem_image, mem_filter] at hm
    obtain ⟨n, ⟨hnG, hnq⟩, rfl⟩ := hm
    simp only [Good, mem_filter, mem_Icc] at hnG
    rw [Nat.mem_factoredNumbers']
    intro p hp hpd
    have hd : q ∣ n := hnq ▸ Nat.prod_primeFactors_dvd n
    have hpn : p ∣ n := hpd.trans (Nat.div_dvd_of_dvd hd)
    rw [← hnq, radpf]
    exact Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  refine step.trans ?_
  -- f(q) Π (p/(p-1))^j = Π (2^(j-1)/p)(p/(p-1))^j ≤ Π j/(p-j)
  rw [← Nat.prod_primeFactors_of_squarefree hsq, fj_prod_primes j _ hqp, Nat.primeFactors_prod hqp,
    ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro p hp
    exact mul_nonneg (fj_nonneg _ _) (by
      have := (hqp p hp).two_le
      have : (1 : ℝ) < p := by exact_mod_cast this
      positivity)
  · intro p hp
    have p5 : 5 ≤ p := hB5 p (hqp p hp) (hqB p hp)
    have p5' : (5 : ℝ) ≤ p := by exact_mod_cast p5
    rw [show fj j p = fj j (p ^ 1) by rw [pow_one], fj_prime_pow j (hqp p hp)]
    rcases hj with rfl | rfl
    · simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.cast_one]
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
    · simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
      have key : (2 : ℝ) * p / (p - 1) ^ 2 ≤ 2 / (p - 2) := by
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
      calc _ = (2 : ℝ) * p / (p - 1) ^ 2 := by
            have : (p : ℝ) - 1 ≠ 0 := by linarith
            push_cast; field_simp; ring
        _ ≤ _ := key


/-! ## The denominator bound -/

/-- `F(K) = Π_{p | K, p ≥ 5} p/(p-1)`. -/
noncomputable def FK (K : ℕ) : ℝ := ∏ p ∈ K.primeFactors.filter (fun p => 5 ≤ p), ((p : ℝ) / (p - 1))

lemma prod_mono_superset (S T : Finset ℕ) (g : ℕ → ℝ) (hST : S ⊆ T) (h1 : ∀ p ∈ T, 1 ≤ g p) :
    ∏ p ∈ S, g p ≤ ∏ p ∈ T, g p := by
  rw [← Finset.prod_sdiff hST]
  have a : 1 ≤ ∏ p ∈ T \ S, g p :=
    Finset.prod_induction g (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl (fun p hp => h1 p (Finset.mem_sdiff.mp hp).1)
  have b : 0 ≤ ∏ p ∈ S, g p :=
    Finset.prod_nonneg (fun p hp => le_trans zero_le_one (h1 p (hST hp)))
  nlinarith

lemma one_le_ratio (p : ℕ) (hp : 2 ≤ p) (j : ℕ) : 1 ≤ ((p : ℝ) / (p - 1)) ^ j := by
  apply one_le_pow₀
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]; linarith

lemma bad_product (j : ℕ) (K : ℕ) (hK : K ≠ 0) :
    ∏ p ∈ (6 * K).primeFactors, ((p : ℝ) / (p - 1)) ^ j ≤ 3 ^ j * FK K ^ j := by
  set KF := K.primeFactors.filter (fun p => 5 ≤ p)
  have hsub : (6 * K).primeFactors ⊆ {2, 3} ∪ KF := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_union, mem_insert, mem_singleton, KF, mem_filter, Nat.mem_primeFactors]
    rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by
      have := hpp.two_le
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
      · left; exact h
      · right; left; exact h
      · exact absurd (h ▸ hpp) (by decide)
      · right; right; exact h) with h | h | h
    · left; left; exact h
    · left; right; exact h
    · right
      refine ⟨⟨hpp, ?_, hK⟩, h⟩
      rcases (Nat.Prime.dvd_mul hpp).mp hpd with h6 | hk
      · exfalso
        have : p ≤ 6 := Nat.le_of_dvd (by norm_num) h6
        interval_cases p <;> simp_all (config := { decide := true })
      · exact hk
  refine (prod_mono_superset _ _ _ hsub (fun p hp => one_le_ratio p (by
    rcases mem_union.mp hp with h | h
    · simp only [mem_insert, mem_singleton] at h; omega
    · simp only [KF, mem_filter] at h; omega) j)).trans (le_of_eq ?_)
  have hdisj : Disjoint ({2, 3} : Finset ℕ) KF := by
    rw [Finset.disjoint_left]; intro p hp hpK
    simp only [mem_insert, mem_singleton] at hp
    simp only [KF, mem_filter] at hpK
    omega
  rw [Finset.prod_union hdisj, Finset.prod_pair (by norm_num), FK, Finset.prod_pow]
  have h23 : (((2 : ℕ) : ℝ) / ((2 : ℕ) - 1)) ^ j * (((3 : ℕ) : ℝ) / ((3 : ℕ) - 1)) ^ j = 3 ^ j := by
    rw [← mul_pow]; norm_num
  rw [h23]

/-- The large-sieve denominator for `ω(p) = j` at primes `p ≥ 5`, `p ∤ K`:
`J ≥ (log Q)^j / (j! 3^j F(K)^j)`. -/
theorem J_lower (j : ℕ) (hj : j = 1 ∨ j = 2) (K Q : ℕ) (hK : K ≠ 0) (hQ : 30 ≤ Q) :
    Real.log Q ^ j / (j.factorial * 3 ^ j * FK K ^ j) ≤
      ∑ q ∈ (Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, 5 ≤ p ∧ ¬ p ∣ K),
        ∏ p ∈ q.primeFactors, ((j : ℝ) / (p - j)) := by
  set B := (6 * K).primeFactors
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have h6K : 6 * K ≠ 0 := by omega
  have notB : ∀ p, p.Prime → (p ∉ B ↔ 5 ≤ p ∧ ¬ p ∣ K) := by
    intro p hp
    simp only [B, Nat.mem_primeFactors, not_and, ne_eq]
    constructor
    · intro h
      have hn : ¬ p ∣ 6 * K := fun hd => h hp hd h6K
      refine ⟨?_, fun hk => hn (dvd_mul_of_dvd_right hk 6)⟩
      have := hp.two_le
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
      · exact absurd (h ▸ (show 2 ∣ 6 * K from dvd_mul_of_dvd_left (by norm_num) K)) hn
      · exact absurd (h ▸ (show 3 ∣ 6 * K from dvd_mul_of_dvd_left (by norm_num) K)) hn
      · exact absurd (h ▸ hp) (by decide)
      · exact h
    · rintro ⟨h5, hk⟩ _ hd _
      rcases (Nat.Prime.dvd_mul hp).mp hd with h6 | h
      · have : p ≤ 6 := Nat.le_of_dvd (by norm_num) h6
        interval_cases p <;> simp_all (config := { decide := true })
      · exact hk h
  have hB5 : ∀ p, p.Prime → p ∉ B → 5 ≤ p := fun p hp h => ((notB p hp).mp h).1
  have hidx : (Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, 5 ≤ p ∧ ¬ p ∣ K)
      = (Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, p ∉ B) := by
    apply Finset.filter_congr; intro q _
    constructor
    · rintro ⟨hs, h⟩; exact ⟨hs, fun p hp => (notB p (Nat.prime_of_mem_primeFactors hp)).mpr (h p hp)⟩
    · rintro ⟨hs, h⟩; exact ⟨hs, fun p hp => (notB p (Nat.prime_of_mem_primeFactors hp)).mp (h p hp)⟩
  rw [hidx]
  refine le_trans ?_ (partIII j hj B hB5 Q)
  have h2 := partII j hj B hBp Q
  have hbad := bad_product j K hK
  have hF : 0 < FK K := Finset.prod_pos (fun p hp => by
    simp only [mem_filter] at hp
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp.2
    apply div_pos <;> linarith)
  have hgood0 : 0 ≤ ∑ n ∈ (Icc 1 Q).filter (fun n => ∀ p ∈ n.primeFactors, p ∉ B), fj j n :=
    sum_nonneg (fun _ _ => fj_nonneg _ _)
  -- Part I
  have h1 : Real.log Q ^ j / j.factorial ≤ ∑ n ∈ Icc 1 Q, fj j n := by
    rcases hj with rfl | rfl
    · have := harmonic_ge_log Q (by omega)
      simp only [fj, Nat.sub_self, pow_zero, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      exact this
    · have := tau_sum_ge Q hQ
      simp only [fj, show 2 - 1 = 1 by rfl, pow_one, Nat.factorial_two, Nat.cast_ofNat]
      exact this
  have hpos : 0 < (3 : ℝ) ^ j * FK K ^ j := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc Real.log Q ^ j = Real.log Q ^ j / j.factorial * j.factorial := by
        field_simp
    _ ≤ (∑ n ∈ Icc 1 Q, fj j n) * j.factorial := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ((3 : ℝ) ^ j * FK K ^ j *
          ∑ n ∈ (Icc 1 Q).filter (fun n => ∀ p ∈ n.primeFactors, p ∉ B), fj j n) * j.factorial := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_right hbad hgood0)
    _ = _ := by ring


/-! ## The arithmetic large sieve and the generic sieve count -/

/-- `Π_{p | q} ω(p)/(p - ω(p))`. -/
noncomputable def hfac (ω : ℕ → ℕ) (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p)

/-- The arithmetic large sieve with numerator `N + 5 Q² (log₂ Q + 2)`:
Montgomery's lemma (`Young.Sieve2.montgomery`, claude-lean-analytic) plus
`ReviewLargeSieve.additive_large_sieve`. Same shape as
`Young.Sieve2.arith_large_sieve`. -/
def ArithLS : Prop :=
  ∀ (A : Finset ℤ) (M : ℤ) (N Q : ℕ), (∀ n ∈ A, M < n ∧ n ≤ M + N) → 0 < Q → 0 < N →
    ∀ ω : ℕ → ℕ, (∀ p : ℕ, p.Prime → p ≤ Q →
      ω p < p ∧ (A.image fun n => n % (p : ℤ)).card ≤ p - ω p) →
    (A.card : ℝ) * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q ≤
      (N : ℝ) + 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 2)

/-- Generic count: if `A ⊆ (M, M+N]` misses `j` classes modulo every prime
`5 ≤ p ≤ Q` with `p ∤ K`, then `|A| (log Q)^j/(j! 3^j F(K)^j) ≤ N + 5Q²(log₂Q+2)`. -/
theorem sieve_count (ls : ArithLS) (j : ℕ) (hj : j = 1 ∨ j = 2) (K : ℕ) (hK : K ≠ 0)
    (A : Finset ℤ) (M : ℤ) (N Q : ℕ) (hA : ∀ n ∈ A, M < n ∧ n ≤ M + N) (hQ : 30 ≤ Q) (hN : 0 < N)
    (hres : ∀ p : ℕ, p.Prime → p ≤ Q → 5 ≤ p → ¬ p ∣ K →
      (A.image fun n => n % (p : ℤ)).card ≤ p - j) :
    (A.card : ℝ) * (Real.log Q ^ j / (j.factorial * 3 ^ j * FK K ^ j)) ≤
      (N : ℝ) + 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 2) := by
  set ω : ℕ → ℕ := fun p => if 5 ≤ p ∧ ¬ p ∣ K then j else 0
  have hj2 : j ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
  have hω : ∀ p : ℕ, p.Prime → p ≤ Q →
      ω p < p ∧ (A.image fun n => n % (p : ℤ)).card ≤ p - ω p := by
    intro p hp hpQ
    simp only [ω]
    split_ifs with h
    · exact ⟨by omega, hres p hp hpQ h.1 h.2⟩
    · refine ⟨hp.pos, ?_⟩
      simp only [Nat.sub_zero]
      have : (A.image fun n => n % (p : ℤ)) ⊆ (Finset.range p).image (fun r : ℕ => (r : ℤ)) := by
        intro x hx
        simp only [mem_image, mem_range] at hx ⊢
        obtain ⟨n, -, rfl⟩ := hx
        refine ⟨(n % (p : ℤ)).toNat, ?_, ?_⟩
        · have h0 := Int.emod_nonneg n (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
          have h1 := Int.emod_lt_of_pos n (by exact_mod_cast hp.pos : (0 : ℤ) < p)
          omega
        · exact Int.toNat_of_nonneg (Int.emod_nonneg n (by exact_mod_cast hp.ne_zero))
      exact (card_le_card this).trans (card_image_le.trans (by simp))
  have hls := ls A M N Q hA (by omega) hN ω hω
  -- the sum of hfac over squarefree q ≥ J_lower's sum
  have hJ := J_lower j hj K Q hK hQ
  have hsum : ∑ q ∈ (Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, 5 ≤ p ∧ ¬ p ∣ K),
      ∏ p ∈ q.primeFactors, ((j : ℝ) / (p - j)) ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q := by
    have hsub : (Icc 1 Q).filter (fun q => Squarefree q ∧ ∀ p ∈ q.primeFactors, 5 ≤ p ∧ ¬ p ∣ K) ⊆
        (Icc 1 Q).filter Squarefree := by
      intro q hq; simp only [mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
    have hfac_nonneg : ∀ q ∈ (Icc 1 Q).filter Squarefree, 0 ≤ hfac ω q := by
      intro q _
      unfold hfac
      apply Finset.prod_nonneg; intro p hp
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      simp only [ω]
      split_ifs with h
      · have : (5 : ℝ) ≤ p := by exact_mod_cast h.1
        have : (j : ℝ) ≤ 2 := by exact_mod_cast hj2
        apply div_nonneg (by positivity); linarith
      · simp
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q hq _ => hfac_nonneg q hq))
    apply sum_congr rfl; intro q hq
    simp only [mem_filter] at hq
    unfold hfac
    apply prod_congr rfl; intro p hp
    simp only [ω, if_pos (hq.2.2 p hp)]
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  calc (A.card : ℝ) * (Real.log Q ^ j / (j.factorial * 3 ^ j * FK K ^ j))
      ≤ (A.card : ℝ) * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q :=
        mul_le_mul_of_nonneg_left (hJ.trans hsum) hA0
    _ ≤ _ := hls


/-! ## (B1): linear forms with prime values -/

/-- The sieved set: `y ∈ (M, M+U]` with every `a_i y + b_i` a prime larger than `X`. -/
noncomputable def formSet {j : ℕ} (a b : Fin j → ℤ) (M : ℤ) (U : ℕ) (X : ℝ) : Finset ℤ :=
  (Ioc M (M + U)).filter (fun y => ∀ i, 0 < a i * y + b i ∧ (a i * y + b i).natAbs.Prime ∧
    X < ((a i * y + b i : ℤ) : ℝ))

lemma residues_le {j : ℕ} (a b : Fin j → ℤ) (M : ℤ) (U : ℕ) (X : ℝ) (p : ℕ) (hp : p.Prime)
    (hpX : (p : ℝ) ≤ X)
    (ha : ∀ i, ¬ (p : ℤ) ∣ a i) (hd : ∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)) :
    ((formSet a b M U X).image fun n => n % (p : ℤ)).card ≤ p - j := by
  have hNZ : NeZero p := ⟨hp.ne_zero⟩
  set A := formSet a b M U X
  -- roots in ZMod p
  set root : Fin j → ZMod p := fun i => -(b i : ZMod p) * (a i : ZMod p)⁻¹
  have hau : ∀ i, (a i : ZMod p) ≠ 0 := by
    intro i h; exact ha i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hinv : ∀ i, (a i : ZMod p) * (a i : ZMod p)⁻¹ = 1 := by
    intro i
    rw [ZMod.mul_inv_eq_gcd]
    have hv : (a i : ZMod p).val ≠ 0 := by rw [ZMod.val_ne_zero]; exact hau i
    have hlt := ZMod.val_lt (a i : ZMod p)
    have hc : Nat.Coprime (a i : ZMod p).val p := Nat.coprime_comm.mp
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hv (Nat.eq_zero_of_dvd_of_lt h hlt)))
    rw [hc.gcd_eq_one]; simp
  have hroot_inj : Function.Injective root := by
    intro i i' h
    by_contra hne
    apply hd i i' hne
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [root] at h
    push_cast
    linear_combination ((a i : ZMod p) * a i') * h - ((a i : ZMod p) * b i') * hinv i'
      + ((a i' : ZMod p) * b i) * hinv i
  set E := Finset.univ.image root
  have hE : E.card = j := by
    rw [Finset.card_image_of_injective _ hroot_inj, Finset.card_univ, Fintype.card_fin]
  -- A avoids the roots
  have avoid : ∀ y ∈ A, (y : ZMod p) ∉ E := by
    intro y hy hyE
    simp only [A, formSet, mem_filter] at hy
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hyE
    obtain ⟨hpos, hprime, hX⟩ := hy.2 i
    have hz : ((a i * y + b i : ℤ) : ZMod p) = 0 := by
      push_cast; rw [← hi]
      simp only [root]
      linear_combination (-(b i : ZMod p)) * hinv i
    have hdvd : (p : ℤ) ∣ a i * y + b i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hdvd' : p ∣ (a i * y + b i).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd; simpa using this
    have heq : p = (a i * y + b i).natAbs := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd'
    have hnat : (((a i * y + b i).natAbs : ℕ) : ℤ) = a i * y + b i := Int.natAbs_of_nonneg hpos.le
    have : ((a i * y + b i : ℤ) : ℝ) = p := by
      calc ((a i * y + b i : ℤ) : ℝ) = (((a i * y + b i).natAbs : ℤ) : ℝ) := by rw [hnat]
        _ = (((a i * y + b i).natAbs : ℕ) : ℝ) := Int.cast_natCast _
        _ = p := by rw [← heq]
    linarith
  -- count residues through ZMod p
  have h1 : (A.image fun n => n % (p : ℤ)).card ≤ (A.image fun n : ℤ => (n : ZMod p)).card := by
    apply card_le_card_of_injOn (fun x : ℤ => (x : ZMod p))
    · intro x hx
      try simp only [Finset.mem_coe] at hx ⊢
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨n, hn, by simp [ZMod.intCast_mod]⟩
    · intro x hx z hz hxz
      try simp only [Finset.mem_coe] at hx hz
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hz
      simp only at hxz
      rw [ZMod.intCast_eq_intCast_iff'] at hxz
      rwa [Int.emod_emod, Int.emod_emod] at hxz
  have h2 : (A.image fun n : ℤ => (n : ZMod p)) ⊆ Finset.univ \ E := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    simp only [mem_sdiff, mem_univ, true_and]; exact avoid y hy
  have h3 := card_le_card h2
  rw [Finset.card_univ_diff, ZMod.card, hE] at h3
  omega


lemma log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- **(B1)**: on an interval of length `U` (`log U ≥ 10^8`), the number of
`y` at which `j = 1, 2` linear forms all take prime values above `√U` is at
most `C_j U F(K)^j/(log U)^j`, `C_1 = 6.1`, `C_2 = 73`. -/
theorem B1 (ls : ArithLS) (j : ℕ) (hj : j = 1 ∨ j = 2) (K : ℕ) (hK : K ≠ 0) (a b : Fin j → ℤ)
    (hgood : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ K →
      (∀ i, ¬ (p : ℤ) ∣ a i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)))
    (M : ℤ) (U : ℕ) (hU : (10 : ℝ) ^ 8 ≤ Real.log U) :
    ((formSet a b M U (Real.sqrt U)).card : ℝ) ≤
      (if j = 1 then 6.1 else 73) * U * FK K ^ j / Real.log U ^ j := by
  set L := Real.log U with hL
  have L0 : 0 < L := by linarith
  have U0 : (0 : ℝ) < U := by
    by_contra h; push_neg at h
    have : (U : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hL, this, Real.log_zero] at hU; linarith
  have sU : Real.sqrt U = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq U0.le (Real.exp_pos _).le, ← Real.exp_add, hL]
    ring_nf; exact (Real.exp_log U0).symm
  have hsq : (L / 2) ^ 2 / 2 ≤ Real.sqrt U := by
    rw [sU]; have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by positivity); linarith
  -- √U ≥ 1000 L
  have sbig : 1000 * L ≤ Real.sqrt U := by nlinarith
  set Q := ⌊Real.sqrt U / L⌋₊ with hQdef
  have hQ1 : (Q : ℝ) ≤ Real.sqrt U / L := Nat.floor_le (by positivity)
  have hQ2 : Real.sqrt U / L - 1 < Q := by
    have := Nat.lt_floor_add_one (Real.sqrt U / L); linarith
  have hQ3 : Real.sqrt U / (2 * L) ≤ Q := by
    have : Real.sqrt U / (2 * L) ≤ Real.sqrt U / L - 1 := by
      rw [div_le_iff₀ (by positivity)]
      have : Real.sqrt U / L * (2 * L) = 2 * Real.sqrt U := by field_simp
      nlinarith
    linarith
  have hQ30 : 30 ≤ Q := by
    have : (30 : ℝ) ≤ Real.sqrt U / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast (show (30 : ℝ) ≤ Q by linarith)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQsU : (Q : ℝ) ≤ Real.sqrt U := hQ1.trans (div_le_self (Real.sqrt_nonneg _) (by linarith))
  have hcount := sieve_count ls j hj K hK (formSet a b M U (Real.sqrt U)) M U Q
    (fun n hn => by
      simp only [formSet, mem_filter, mem_Ioc] at hn; exact hn.1)
    hQ30 (by exact_mod_cast U0)
    (fun p hp hpQ h5 hpK => by
      have := residues_le a b M U (Real.sqrt U) p hp
        ((show (p : ℝ) ≤ Q by exact_mod_cast hpQ).trans hQsU)
        (hgood p hp h5 hpK).1 (hgood p hp h5 hpK).2
      exact this)
  -- numerics
  have hlogQ : 0.4997 * L ≤ Real.log Q := by
    have h1 : Real.log (Real.sqrt U / (2 * L)) ≤ Real.log Q := Real.log_le_log (by positivity) hQ3
    rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt U0.le] at h1
    have h2 : Real.log (2 * L) ≤ 2 * Real.sqrt (2 * L) := log_le_sqrt _ (by positivity)
    have h3 : Real.sqrt (2 * L) ≤ 0.00015 * L := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith
  have hlog2Q : (Nat.log 2 Q : ℝ) ≤ 0.73 * L := by
    have h1 : 2 ^ Nat.log 2 Q ≤ Q := Nat.pow_log_le_self 2 (by omega)
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 Q) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast h1)
    rw [Real.log_pow] at h2
    have h3 : Real.log Q ≤ L / 2 := by
      have := Real.log_le_log hQpos hQsU
      rwa [Real.log_sqrt U0.le] at this
    have l2 : 0.6931 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h4 : (Nat.log 2 Q : ℝ) * 0.6931 ≤ L / 2 := by
      have := mul_le_mul_of_nonneg_left l2.le (Nat.cast_nonneg (Nat.log 2 Q))
      linarith
    linarith
  have hnum : (U : ℝ) + 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 2) ≤ U * (1 + 4 / L) := by
    have hQ2' : (Q : ℝ) ^ 2 ≤ U / L ^ 2 := by
      have : (Q : ℝ) ^ 2 ≤ (Real.sqrt U / L) ^ 2 := pow_le_pow_left₀ hQpos.le hQ1 2
      rwa [div_pow, Real.sq_sqrt U0.le] at this
    have : 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 2) ≤ 5 * (U / L ^ 2) * (0.73 * L + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQ2' (by norm_num)) (by linarith) (by positivity) (by positivity)
    have e : 5 * (U / L ^ 2) * (0.73 * L + 2) ≤ U * (4 / L) := by
      rw [show 5 * (U / L ^ 2) * (0.73 * L + 2) = U * ((3.65 * L + 10) / L ^ 2) by field_simp; ring]
      apply mul_le_mul_of_nonneg_left _ U0.le
      rw [div_le_div_iff₀ (by positivity) L0]; nlinarith
    nlinarith
  have hF : 0 < FK K := Finset.prod_pos (fun p hp => by
    simp only [mem_filter] at hp
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp.2
    apply div_pos <;> linarith)
  set c := ((formSet a b M U (Real.sqrt U)).card : ℝ)
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have hden : 0 < (j.factorial : ℝ) * 3 ^ j * FK K ^ j := by positivity
  have hlogQpos : 0 < Real.log Q := by nlinarith
  -- c ≤ U(1+4/L) j! 3^j F^j / (log Q)^j
  have hc : c ≤ U * (1 + 4 / L) * ((j.factorial : ℝ) * 3 ^ j * FK K ^ j) / Real.log Q ^ j := by
    rw [le_div_iff₀ (by positivity)]
    have := hcount.trans hnum
    rw [mul_div_assoc', div_le_iff₀ hden] at this
    linarith
  refine hc.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hQj : (0.4997 * L) ^ j ≤ Real.log Q ^ j := pow_le_pow_left₀ (by positivity) hlogQ j
  rcases hj with rfl | rfl
  · simp only [if_true, Nat.factorial_one, Nat.cast_one, pow_one, one_mul] at hQj ⊢
    have : (1 + 4 / L) ≤ 1.00001 := by
      have : 4 / L ≤ 0.00001 := by rw [div_le_iff₀ L0]; linarith
      linarith
    have hU0 : 0 ≤ (U : ℝ) * FK K := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hU0]
  · simp only [show (2 : ℕ) ≠ 1 by norm_num, if_false, Nat.factorial_two, Nat.cast_ofNat] at hQj ⊢
    have : (1 + 4 / L) ≤ 1.00001 := by
      have : 4 / L ≤ 0.00001 := by rw [div_le_iff₀ L0]; linarith
      linarith
    have hU0 : 0 ≤ (U : ℝ) * FK K ^ 2 := by positivity
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    nlinarith [mul_le_mul_of_nonneg_left this hU0, mul_le_mul_of_nonneg_left hQj hU0]

end ReviewSieve
