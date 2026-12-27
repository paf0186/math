/- Source: claude-young-review, Review/Lemma1/SBound.lean. -/
import WithBV.Review.Lemma1.Cong

/-!
# The von Neumann bound for the box sums

`S_bound`: for weights supported on odd integers in `[0, N)` and bounded
by `B`, and a prime `P > 20 N`,
`|Ssum W| <= P^7 B^17 (gS_17(W_j0))^(1/2^17) + (2N+1)^6 B^18`
for any slot `j0`. The congruences are expanded into phases (`cong_avg`),
which drop out of the Gowers sums (`cubeProd_phase`); the `h = 0` slice
is bounded trivially.
-/

open Finset Real ComplexConjugate

namespace Review.Lemma1

open Review.Almost

theorem gZ_phase {k : ℕ} (f : ℤ → ℂ) (β : ℝ) : gZ (k + 2) (fun n => f n * ph β n) = gZ (k + 2) f := by
  unfold gZ
  exact tsum_congr fun p => cubeProd_phase f β p.1 p.2

theorem norm_ph (β : ℝ) (n : ℤ) : ‖ph β n‖ = 1 := by rw [ph_eq]; exact norm_ee _

theorem norm_cong_le (Δ : ℕ) (x : Fin 7 → ℤ) : ‖cong Δ x‖ ≤ 1 := by
  rw [cong_eq]; split_ifs <;> simp

theorem card_hzero (N : ℕ) :
    ∑ x ∈ boxZ 7 N, (if x 2 = 0 then (1 : ℝ) else 0) = (2 * N + 1) ^ 6 := by
  have := box_split (β := ℝ) N (fun _ _ h => if h = 0 then 1 else 0) (fun _ _ _ _ _ => 1)
  simp only [prod_const_one, mul_one] at this
  rw [this]
  have hc : (Icc (-(N : ℤ)) N).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  simp only [sum_const, hc, nsmul_eq_mul, mul_one, prod_const, card_univ, Fintype.card_fin,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_Icc]
  rw [if_pos (by constructor <;> omega)]
  push_cast; ring

/-- The von Neumann bound for one target slot. -/
theorem S_bound {P N : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (W : Fin 18 → ℤ → ℂ) (hW : ∀ j u, W j u ≠ 0 → 0 ≤ u ∧ u < N ∧ Odd u)
    (j0 : Fin 18) (B Bt : ℝ) (hB : 1 ≤ B) (hWB : ∀ j ≠ j0, ∀ u, ‖W j u‖ ≤ B)
    (hWt : ∀ u, ‖W j0 u‖ ≤ Bt) (hP : 20 * N < P) :
    ‖Ssum Δ N W‖ ≤ (P : ℝ) ^ 7 * B ^ 17 * ((gS 17 (lift P (W j0))).re) ^ (1 / 2 ^ 17 : ℝ) +
      (2 * N + 1) ^ 6 * (B ^ 17 * Bt) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  set C : ℝ := (P : ℝ) ^ 7 * B ^ 17
  set G : ℝ := (gS 17 (lift P (W j0))).re
  have G0 : 0 ≤ G := gS_nonneg 16 _
  -- one phase family
  have one : ∀ a : (c : Fin 11) → Fin (mc Δ c),
      ‖∑ x ∈ boxZ 7 N, ∏ j, (fun j n => W j n * ph (βj Δ a j) n) j (psiZ Mf x j)‖ ≤
        C * G ^ (1 / 2 ^ 17 : ℝ) := by
    intro a
    have tr := transfer (d := 7) (m := 16) (N := N) (N1 := N) hP2 Mf Rm Rm_Mf
      (fun j n => W j n * ph (βj Δ a j) n)
      (fun j u hu => hW j u (left_ne_zero_of_mul hu))
      (fun k => by nlinarith [Rm_abs k, (show (0 : ℤ) ≤ N by positivity)])
      (by omega)
      (fun j => by nlinarith [Mf_abs j, (show (0 : ℤ) ≤ N by positivity),
                    (show (20 * N : ℤ) < P by exact_mod_cast hP)])
      (by omega) j0 (fun j hj => Mf_minor_cast hP2 j0 j (Ne.symm hj)) B (by linarith)
      (fun j hj u => by rw [norm_mul, norm_ph, mul_one]; exact hWB j hj u)
    have ph0 := gZ_phase (k := 15) (W j0) (βj Δ a j0)
    have eZ := gZ_eq (P := P) (N := N) (k := 17) (W j0)
      (fun n hn => ⟨(hW j0 n hn).1, (hW j0 n hn).2.1⟩) (by omega) (by omega)
    rw [ph0, eZ] at tr
    have re_eq : ((P : ℂ) ^ (17 + 1) * gS 17 (lift P (W j0))).re = (P : ℝ) ^ 18 * G := by
      rw [show ((P : ℂ) ^ (17 + 1)) = (((P : ℝ) ^ 18 : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
    rw [re_eq] at tr
    have hP18 : ((P : ℝ) ^ (16 + 2))⁻¹ * ((P : ℝ) ^ 18 * G) = G := by
      field_simp
    rw [mul_assoc, hP18] at tr
    -- take the 2^17-th root
    set S := ‖∑ x ∈ boxZ 7 N, ∏ j, (fun j n => W j n * ph (βj Δ a j) n) j (psiZ Mf x j)‖
    have C0 : 0 ≤ C := by positivity
    have e : (2 : ℕ) ^ (16 + 1) = 2 ^ 17 := rfl
    rw [e] at tr
    by_contra hlt
    push Not at hlt
    have hpow : (C * G ^ (1 / 2 ^ 17 : ℝ)) ^ (2 ^ 17 : ℕ) = C ^ (2 ^ 17 : ℕ) * G := by
      rw [mul_pow, ← rpow_natCast (G ^ (1 / 2 ^ 17 : ℝ)), ← rpow_mul G0]
      norm_num
    have key := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (2 ^ 17 : ℕ) ≠ 0)
    rw [hpow] at key
    have eC : (P : ℝ) ^ 7 * B ^ (16 + 1) = C := rfl
    rw [eC] at tr
    exact absurd (lt_of_lt_of_le key (by convert tr using 2)) (lt_irrefl _)
  -- split off the h = 0 slice
  set T1 := ∑ x ∈ boxZ 7 N, cong Δ x * ∏ j, W j (psiZ Mf x j)
  set T2 := ∑ x ∈ boxZ 7 N, cong Δ x * (if x 2 = 0 then (1 : ℂ) else 0) * ∏ j, W j (psiZ Mf x j)
  have split : Ssum Δ N W = T1 - T2 := by
    unfold Ssum; simp only [T1, T2]; rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold hne; split_ifs <;> simp_all
  -- T1 as an average over phase families
  have hT1 : T1 = avg (fun a : (c : Fin 11) → Fin (mc Δ c) => ee (γa Δ a) *
      ∑ x ∈ boxZ 7 N, ∏ j, (fun j n => W j n * ph (βj Δ a j) n) j (psiZ Mf x j)) := by
    simp only [T1, cong_avg Δ hΔ, phases_regroup]
    unfold avg
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    simp only [prod_mul_distrib]; ring
  have b1 : ‖T1‖ ≤ C * G ^ (1 / 2 ^ 17 : ℝ) := by
    rw [hT1]
    have : Nonempty ((c : Fin 11) → Fin (mc Δ c)) := ⟨fun c => ⟨0, by fin_cases c <;> simp [mc] <;> omega⟩⟩
    refine (norm_avg_le _).trans ((ravg_mono fun a => ?_).trans (ravg_const _).le)
    rw [norm_mul, norm_ee, one_mul]
    exact one a
  have Bt0 : 0 ≤ Bt := le_trans (norm_nonneg _) (hWt 0)
  have b2 : ‖T2‖ ≤ (2 * N + 1) ^ 6 * (B ^ 17 * Bt) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← card_hzero N, mul_comm, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul, norm_mul]
    have pB : ‖∏ j, W j (psiZ Mf x j)‖ ≤ B ^ 17 * Bt := by
      rw [norm_prod, ← mul_prod_erase univ _ (mem_univ j0)]
      have : ∏ i ∈ univ.erase j0, ‖W i (psiZ Mf x i)‖ ≤ B ^ 17 := by
        calc ∏ i ∈ univ.erase j0, ‖W i (psiZ Mf x i)‖ ≤ ∏ _i ∈ univ.erase j0, B :=
              prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => hWB i (ne_of_mem_erase hi) _
          _ = B ^ 17 := by rw [prod_const, card_erase_of_mem (mem_univ _)]; simp
      calc ‖W j0 (psiZ Mf x j0)‖ * ∏ i ∈ univ.erase j0, ‖W i (psiZ Mf x i)‖ ≤ Bt * B ^ 17 :=
            mul_le_mul (hWt _) this (prod_nonneg fun _ _ => norm_nonneg _) Bt0
        _ = B ^ 17 * Bt := by ring
    have c1 := norm_cong_le Δ x
    split_ifs with h0
    · simp only [norm_one, mul_one]
      have : 0 ≤ B ^ 17 * Bt := by positivity
      nlinarith [norm_nonneg (cong Δ x), norm_nonneg (∏ j, W j (psiZ Mf x j))]
    · simp only [norm_zero, mul_zero, zero_mul]; positivity
  rw [split]
  exact (norm_sub_le _ _).trans (add_le_add b1 b2)

end Review.Lemma1
