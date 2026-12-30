/- Source: claude-review-four, Young/Review/Converge.lean. -/
import WithBV.Four.Young52

/-!
# `sum_h G(h)^K / h^(3/2)` is bounded

`G(h)^K <= C h^(1/4)` (large primes contribute at most `p^(1/4)` each,
small primes a bounded factor), and `sum h^(-5/4) <= 5` by telescoping.
-/

open Finset Real
namespace Young.Review

theorem one_add_pow_le {K p : ℕ} (hp : 16 + 8*K ≤ p) :
    (1 + 4/(p:ℝ))^K ≤ (p:ℝ) ^ (1/4:ℝ) := by
  have p16 : (16:ℝ) ≤ p := by exact_mod_cast (by omega : 16 ≤ p)
  have p0 : (0:ℝ) < p := by linarith
  have h1 : (1 + 4/(p:ℝ))^K ≤ exp (4*K/p) := by
    calc (1 + 4/(p:ℝ))^K ≤ (exp (4/p))^K :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (4/(p:ℝ))]) K
      _ = exp (4*K/p) := by rw [← exp_nat_mul]; ring_nf
  have h2 : exp (4*K/(p:ℝ)) ≤ 2 := by
    have : 4*(K:ℝ)/p ≤ 1/2 := by
      rw [div_le_iff₀ p0]
      have : (16:ℝ) + 8*K ≤ p := by exact_mod_cast hp
      linarith
    calc exp (4*K/(p:ℝ)) ≤ exp (1/2) := exp_le_exp.mpr this
      _ ≤ 2 := by
        have := exp_one_lt_d9
        have e : exp (1/2:ℝ) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
        nlinarith [exp_pos (1/2:ℝ)]
  have h3 : (2:ℝ) ≤ (p:ℝ) ^ (1/4:ℝ) := by
    have e : (16:ℝ) ^ (1/4:ℝ) = 2 := by
      rw [show (16:ℝ) = 2^(4:ℕ) by norm_num, show (1/4:ℝ) = ((4:ℕ):ℝ)⁻¹ by norm_num,
        pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    rw [← e]
    exact rpow_le_rpow (by norm_num) (by exact_mod_cast (by omega : 16 ≤ p)) (by norm_num)
  linarith

theorem G_pow_le (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h →
    Gz h ^ K ≤ C * (h:ℝ) ^ (1/4:ℝ) := by
  set P0 := 16 + 8*K
  refine ⟨(5:ℝ)^(K*P0), by positivity, fun h h1 => ?_⟩
  unfold Gz Gf
  rw [Int.natAbs_natCast, ← prod_pow, ← prod_filter_mul_prod_filter_not h.primeFactors (· < P0)]
  have small : ∏ p ∈ h.primeFactors.filter (· < P0), (1 + 4/(p:ℝ))^K ≤ (5:ℝ)^(K*P0) := by
    calc _ ≤ ∏ p ∈ h.primeFactors.filter (· < P0), (5:ℝ)^K := by
          refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
          apply pow_le_pow_left₀ (by positivity)
          have : (1:ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt.le
          have : 4/(p:ℝ) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
      _ = ((5:ℝ)^K) ^ (h.primeFactors.filter (· < P0)).card := by rw [prod_const]
      _ ≤ (5:ℝ)^(K*P0) := by
          rw [← pow_mul]
          apply pow_le_pow_right₀ (by norm_num)
          apply Nat.mul_le_mul_left
          calc (h.primeFactors.filter (· < P0)).card ≤ (range P0).card :=
                card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
            _ = P0 := card_range _
  have large : ∏ p ∈ h.primeFactors.filter (fun p => ¬ p < P0), (1 + 4/(p:ℝ))^K ≤
      (h:ℝ) ^ (1/4:ℝ) := by
    calc _ ≤ ∏ p ∈ h.primeFactors.filter (fun p => ¬ p < P0), (p:ℝ) ^ (1/4:ℝ) :=
          prod_le_prod₀ (fun p _ => by positivity) fun p hp => one_add_pow_le (by
            have := (mem_filter.mp hp).2; omega)
      _ = (∏ p ∈ h.primeFactors.filter (fun p => ¬ p < P0), (p:ℝ)) ^ (1/4:ℝ) :=
          finsetProd_rpow _ _ (fun p _ => by positivity) _
      _ ≤ (h:ℝ) ^ (1/4:ℝ) := by
          apply rpow_le_rpow (by positivity) _ (by norm_num)
          have d : (∏ p ∈ h.primeFactors.filter (fun p => ¬ p < P0), p) ≤ h :=
            (Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
              (Nat.prod_primeFactors_dvd h)))
          have := (Nat.cast_le (α := ℝ)).mpr d
          push_cast at this; exact this
  calc _ ≤ (5:ℝ)^(K*P0) * (h:ℝ) ^ (1/4:ℝ) :=
        mul_le_mul small large (prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := rfl

/-- `h^(-5/4) <= 4((h-1)^(-1/4) - h^(-1/4))` for `h >= 2`. -/
theorem tele54 {h : ℕ} (hh : 2 ≤ h) :
    1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ)) ≤
      4 * (1 / ((h-1:ℕ):ℝ) ^ (1/4:ℝ) - 1 / (h:ℝ) ^ (1/4:ℝ)) := by
  set a := ((h-1:ℕ):ℝ) ^ (1/4:ℝ)
  set b := (h:ℝ) ^ (1/4:ℝ)
  have hr : ∀ x : ℝ, 0 ≤ x → (x ^ (1/4:ℝ))^4 = x := fun x hx => by
    rw [← rpow_natCast, ← rpow_mul hx]; norm_num
  have h1 : (1:ℝ) ≤ ((h-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ h-1)
  have a1 : 1 ≤ a := one_le_rpow h1 (by norm_num)
  have b1 : a ≤ b := rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : h-1 ≤ h))
    (by norm_num)
  have ha4 : a^4 = (h:ℝ) - 1 := by
    rw [hr _ (by positivity), Nat.cast_sub (by omega : 1 ≤ h)]; push_cast; ring
  have hb4 : b^4 = (h:ℝ) := hr _ (by positivity)
  have hbh : (h:ℝ) * b = b^5 := by rw [← hb4]; ring
  rw [hbh]
  have d : b^4 - a^4 = 1 := by rw [ha4, hb4]; ring
  -- 1/a - 1/b = (b - a)/(ab) and (b - a)(b+a)(b^2+a^2) = 1
  have f : (b - a) * ((b + a) * (b^2 + a^2)) = 1 := by nlinarith [d]
  have b0 : 0 < b := by linarith
  have a0 : 0 < a := by linarith
  have g : (b + a) * (b^2 + a^2) ≤ 4 * b^3 := by
    have g1 : b + a ≤ 2 * b := by linarith
    have g2 : b^2 + a^2 ≤ 2 * b^2 := by nlinarith
    calc (b + a) * (b^2 + a^2) ≤ (2 * b) * (2 * b^2) :=
          mul_le_mul g1 g2 (by positivity) (by positivity)
      _ = 4 * b^3 := by ring
  have hba : 1 / (4 * b^3) ≤ b - a := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left g (by nlinarith : (0:ℝ) ≤ b - a)]
  rw [div_sub_div _ _ a0.ne' b0.ne', show 4 * ((1*b - a*1)/(a*b)) = (b - a)*4/(a*b) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have k : 1 ≤ (b - a) * 4 * b^3 := by
    rw [div_le_iff₀ (by positivity)] at hba; linarith
  have ab : a * b ≤ b^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ b^2)]

theorem sum54' (N : ℕ) (hN : 1 ≤ N) :
    ∑ h ∈ Icc 1 N, 1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ)) ≤ 5 - 4 / (N:ℝ) ^ (1/4:ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp; norm_num
  | succ N h ih =>
    rw [sum_Icc_succ_top (by omega)]
    have t := tele54 (h := N+1) (by omega)
    simp only [Nat.add_sub_cancel] at t
    push_cast at t ⊢
    have e1 : 4 / (N:ℝ) ^ (1/4:ℝ) = 4 * (1 / (N:ℝ) ^ (1/4:ℝ)) := by ring
    have e2 : 4 / ((N:ℝ) + 1) ^ (1/4:ℝ) = 4 * (1 / ((N:ℝ) + 1) ^ (1/4:ℝ)) := by ring
    linarith

theorem sum54 (N : ℕ) : ∑ h ∈ Icc 1 N, 1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ)) ≤ 5 := by
  rcases Nat.lt_or_ge N 1 with h | h
  · interval_cases N; simp
  · have := sum54' N h
    have : 0 ≤ 4 / (N:ℝ) ^ (1/4:ℝ) := by positivity
    linarith

end Young.Review
