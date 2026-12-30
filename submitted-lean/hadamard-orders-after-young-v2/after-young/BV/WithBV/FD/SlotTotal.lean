/- Source: claude-review-four, Young/FD/SlotTotal.lean. -/
import WithBV.FD.Ind

/-!
# One slot of the telescoped transfer

For a slot function `iota(n) (lambda(n) - C_R(n))`:
`lambda - C_R = (Lambda - Lambda~_R) - (Lambda - lambda) + (Lambda~_R - cramer_R)`.
The first part is Teravainen's (`tera_slot`, after expanding the class
indicator into phases), the prime powers and the Siegel term are bounded
trivially (`triv_slot`).
-/

open Finset Real

namespace Young.FD
open Young.Review Young.FM Review.Lemma1
open scoped Classical

theorem iota_le (X' H : ℝ) (m : ℕ) (n : ℤ) : ‖iota X' H m n‖ ≤ 1 := by
  unfold iota Review.Lemma1.ind; split_ifs <;> simp

theorem iota_supp {X' H : ℝ} {m : ℕ} {n : ℤ} (h : iota X' H m n ≠ 0) :
    X' < n ∧ (n:ℝ) ≤ X' + H := by
  by_contra hc
  apply h
  unfold iota Review.Lemma1.ind
  rw [if_neg hc]; simp

/-- The decomposition of `lambda - C_R` at positive integers. -/
theorem lam_split (c0 R : ℝ) (n : ℤ) (hn : 0 < n) :
    ((lam n.toNat : ℂ) - Cz R n.toNat) = diffT c0 R n +
      ((lam n.toNat : ℂ) - ArithmeticFunction.vonMangoldt n.toNat) +
      (siegelModel c0 R n.toNat - (cramer R n.toNat : ℂ)) := by
  unfold diffT
  rw [if_pos hn, cramer_eq_Cz]
  ring

theorem lam_sub_vonMangoldt (n : ℕ) :
    ‖(lam n : ℂ) - ArithmeticFunction.vonMangoldt n‖ =
      if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
  unfold lam
  by_cases h : n.Prime
  · rw [if_pos h, if_neg (not_not.mpr h), ArithmeticFunction.vonMangoldt_apply_prime h]; simp
  · rw [if_neg h, if_pos h]
    simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem slot_total {P N N1 : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (W W' : Fin 18 → ℤ → ℂ)
    (j : Fin 18) (hW : ∀ i u, W i u ≠ 0 → 0 ≤ u ∧ u < N ∧ Odd u)
    (hW' : ∀ i u, W' i u ≠ 0 → 0 ≤ u ∧ u < N ∧ Odd u)
    (B : ℝ) (hB : 0 < B) (hWB : ∀ i u, ‖W i u‖ ≤ B) (hW'B : ∀ i u, ‖W' i u‖ ≤ B)
    (hN1 : 3 * N ≤ 2 * N1) (hP1 : 2 * N1 < P) (hPM : 6 * N1 + 1 + N ≤ P) (hPN : 18 * N ≤ P)
    (c0 R η : ℝ) (hη : 0 ≤ η) (hgap : ∀ s : SiegelZero c0 R, s.β ≤ 1 - η)
    (hCz : ∀ n, Cz R n ≤ B)
    (X' H : ℝ) (m : ℕ) (hm : 1 ≤ m) (hX1 : 1 ≤ X')
    (hI : ∀ n : ℤ, X' < n ∧ (n : ℝ) ≤ X' + H → 0 ≤ n ∧ n < N)
    (hne : ∃ n : ℤ, X' < n ∧ (n : ℝ) ≤ X' + H)
    (cT : ℝ) (hcT : 0 ≤ cT) (hb : normI 17 X' H (diffT c0 R) ≤ cT) :
    ‖Bsum (hyb W W' j (fun n => iota X' H m n * ((lam n.toNat : ℂ) - Cz R n.toNat))) N1‖ ≤
      (P : ℝ) ^ 7 * B ^ 17 * cT +
        B ^ 17 * (2 * N1 + 1) ^ 6 * (2 * √(N:ℝ) * log N) +
        B ^ 17 * (2 * N1 + 1) ^ 6 * (N * (B * X' ^ (-η))) := by
  have hN0 : (1:ℝ) ≤ N := by
    obtain ⟨n, hn⟩ := hne
    have := hI n hn
    have : (1:ℤ) ≤ N := by omega
    exact_mod_cast this
  -- split the slot function
  have split : ∀ n : ℤ, iota X' H m n * ((lam n.toNat : ℂ) - Cz R n.toNat) =
      iota X' H m n * diffT c0 R n +
        iota X' H m n * ((lam n.toNat : ℂ) - ArithmeticFunction.vonMangoldt n.toNat) +
        iota X' H m n * (siegelModel c0 R n.toNat - (cramer R n.toNat : ℂ)) := by
    intro n
    by_cases h : iota X' H m n = 0
    · rw [h]; ring
    · have := iota_supp h
      have hn : (0:ℝ) < n := by linarith
      rw [lam_split c0 R n (by exact_mod_cast hn)]; ring
  rw [show (fun n => iota X' H m n * ((lam n.toNat : ℂ) - Cz R n.toNat)) =
      (fun n => (fun n => iota X' H m n * diffT c0 R n +
        iota X' H m n * ((lam n.toNat : ℂ) - ArithmeticFunction.vonMangoldt n.toNat)) n +
        iota X' H m n * (siegelModel c0 R n.toNat - (cramer R n.toNat : ℂ))) from funext split,
    bsum_add, bsum_add]
  have B17 : 0 ≤ B ^ 17 := by positivity
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · -- Teravainen
    have phases : ∀ n : ℤ, iota X' H m n * diffT c0 R n =
        ∑ t : Fin m, ((m : ℂ)⁻¹ * ee (-((t : ℝ) * 1 / m))) *
          (diffT c0 R n * Review.Lemma1.ind X' H n * ph ((t : ℝ) / m) n) := by
      intro n
      unfold iota
      rw [ind_dvd_phases m hm 1 n, mul_sum, sum_mul]
      refine sum_congr rfl fun t _ => ?_
      push_cast; ring
    rw [show (fun n => iota X' H m n * diffT c0 R n) = (fun n => ∑ t : Fin m,
        ((m : ℂ)⁻¹ * ee (-((t : ℝ) * 1 / m))) *
          (diffT c0 R n * Review.Lemma1.ind X' H n * ph ((t : ℝ) / m) n)) from funext phases,
      bsum_linear]
    refine (norm_sum_le _ _).trans ?_
    have each : ∀ t : Fin m, ‖((m : ℂ)⁻¹ * ee (-((t : ℝ) * 1 / m))) *
        Bsum (hyb W W' j (fun n => diffT c0 R n * Review.Lemma1.ind X' H n *
          ph ((t : ℝ) / m) n)) N1‖ ≤ (m : ℝ)⁻¹ * ((P : ℝ) ^ 7 * B ^ 17 * cT) := by
      intro t
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have he : ‖ee (-((t : ℝ) * 1 / m))‖ = 1 := by unfold ee; rw [Complex.norm_exp]; simp
      rw [he, mul_one]
      exact mul_le_mul_of_nonneg_left (tera_slot hP2 W W' j (diffT c0 R) X' H _ cT hcT hI hne hb
        hW hW' B hB hWB hW'B hN1 hP1 hPM hPN) (by positivity)
    refine (sum_le_sum fun t _ => each t).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp
  · -- prime powers
    refine (triv_slot W W' j _ N N1 (fun u hu => hI u (iota_supp (left_ne_zero_of_mul hu)))
      B hB.le hWB hW'B).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hNn : 1 ≤ N := by exact_mod_cast hN0
    set f : ℕ → ℝ := fun n => if ¬ n.Prime then ArithmeticFunction.vonMangoldt n else 0
    have fn : ∀ n, 0 ≤ f n := fun n => by
      simp only [f]; split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg
    have f0 : f 0 = 0 := by simp [f]
    calc ∑ n ∈ range N, ‖iota X' H m n * ((lam (n:ℤ).toNat : ℂ) -
          ArithmeticFunction.vonMangoldt (n:ℤ).toNat)‖
        ≤ ∑ n ∈ range N, f n := by
          refine sum_le_sum fun n _ => ?_
          rw [norm_mul, Int.toNat_natCast, lam_sub_vonMangoldt]
          have := iota_le X' H m n
          have := fn n
          calc ‖iota X' H m ↑n‖ * f n ≤ 1 * f n := mul_le_mul_of_nonneg_right ‹_› (fn n)
            _ = f n := one_mul _
      _ = ∑ n ∈ (range N).erase 0, f n := (sum_erase _ f0).symm
      _ ≤ ∑ n ∈ Ioc 0 N, f n := sum_le_sum_of_subset_of_nonneg (fun n hn => by
            simp only [mem_erase, mem_range, mem_Ioc] at hn ⊢; omega) (fun n _ _ => fn n)
      _ = ∑ n ∈ Ioc 0 ⌊(N:ℝ)⌋₊ with ¬n.Prime, ArithmeticFunction.vonMangoldt n := by
          rw [Nat.floor_natCast, sum_filter]
      _ = Chebyshev.psi N - Chebyshev.theta N := (Chebyshev.psi_sub_theta_eq_sum_not_prime _).symm
      _ ≤ 2 * √(N:ℝ) * log N := Chebyshev.psi_sub_theta_le hN0
  · -- Siegel
    refine (triv_slot W W' j _ N N1 (fun u hu => hI u (iota_supp (left_ne_zero_of_mul hu)))
      B hB.le hWB hW'B).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have each : ∀ n ∈ range N, ‖iota X' H m (n:ℤ) * (siegelModel c0 R (n:ℤ).toNat -
        (cramer R (n:ℤ).toNat : ℂ))‖ ≤ B * X' ^ (-η) := by
      intro n _
      rw [norm_mul, Int.toNat_natCast]
      by_cases h : iota X' H m n = 0
      · rw [h, norm_zero, zero_mul]; positivity
      · have hs := iota_supp h
        have n1 : X' < n := by exact_mod_cast hs.1
        have hn1 : 1 ≤ n := by
          have : (1:ℝ) < n := by linarith
          exact_mod_cast this.le
        have sd := siegel_diff c0 R η hη hgap n hn1
        have cB : cramer R n ≤ B := by rw [cramer_eq_Cz]; exact hCz n
        have c0' : 0 ≤ cramer R n := by rw [cramer_eq_Cz]; exact Cz_nonneg R n
        have pw : (n:ℝ) ^ (-η) ≤ X' ^ (-η) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) n1.le (by linarith)
        calc ‖iota X' H m n‖ * ‖siegelModel c0 R n - (cramer R n : ℂ)‖
            ≤ 1 * (cramer R n * (n:ℝ) ^ (-η)) :=
              mul_le_mul (iota_le _ _ _ _) sd (norm_nonneg _) zero_le_one
          _ ≤ B * X' ^ (-η) := by
              rw [one_mul]
              exact mul_le_mul cB pw (by positivity) hB.le
    calc ∑ n ∈ range N, ‖iota X' H m (n:ℤ) * (siegelModel c0 R (n:ℤ).toNat -
          (cramer R (n:ℤ).toNat : ℂ))‖ ≤ ∑ n ∈ range N, B * X' ^ (-η) := sum_le_sum each
      _ = N * (B * X' ^ (-η)) := by rw [sum_const, card_range, nsmul_eq_mul]

end Young.FD
