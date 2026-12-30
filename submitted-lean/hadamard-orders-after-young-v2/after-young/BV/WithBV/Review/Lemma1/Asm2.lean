/- Source: claude-young-review, Review/Lemma1/Asm2.lean. -/
import WithBV.Review.Lemma1.Asm1

/-!
# Assembly, part 2: the telescoping slots of steps A and B
-/

open Finset Real

namespace Review.Lemma1

open Review.Almost ArithmeticFunction

/-- Teravainen's interval for slot `j`. -/
noncomputable def X0f (Y : ℝ) (j : Fin 18) : ℝ := (⌈jlo Y j⌉ : ℝ) - 1
noncomputable def H0f (Y : ℝ) (j : Fin 18) : ℝ := jhi Y j - X0f Y j

theorem ind_X0f (Y : ℝ) (j : Fin 18) (n : ℤ) : ind (X0f Y j) (H0f Y j) n = indI (jlo Y j) (jhi Y j) n :=
  ind_eq_indI _ _ n

theorem norm_indI_eq {a b : ℝ} {n : ℤ} (h : indI a b n ≠ 0) : indI a b n = 1 := by
  unfold indI at h ⊢; split_ifs at h ⊢ with h1
  · rfl
  · exact absurd rfl h

theorem cramer_even (w : ℝ) (hw : 2 ≤ w) (n : ℕ) (hn : Even n) : cramer w n = 0 := by
  unfold cramer Pw
  rw [if_neg]
  intro hc
  have h2 : 2 ∣ primorial ⌊w⌋₊ := by
    unfold primorial
    exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by
      have := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ w by exact_mod_cast hw); omega), Nat.prime_two⟩)
  have := Nat.Coprime.coprime_dvd_right h2 hc
  rw [Nat.coprime_two_right] at this
  exact (Nat.not_even_iff_odd.mpr this) hn

theorem siegelModel_even (c0 w : ℝ) (hw : 2 ≤ w) (n : ℕ) (hn : Even n) : siegelModel c0 w n = 0 := by
  unfold siegelModel
  split_ifs <;> simp [cramer_even w hw n hn]

/-- The comparison sums: `|T 1_odd - D 1_J| <= Lambda - lambda` pointwise, when `T` agrees with
`D` or with `lambda - Lambda~` on odd `n` in `J`. -/
theorem S0_point {Y : ℝ} (hY : 1 ≤ Y) (j : Fin 18) (c0 w : ℝ) (hw : 2 ≤ w) (T : ℤ → ℂ)
    (hT : ∀ n : ℤ, Odd n → indI (jlo Y j) (jhi Y j) n ≠ 0 →
      T n = (wl n - siegelModel c0 w n.toNat) ∨ T n = diffT c0 w n)
    (hT0 : ∀ n, indI (jlo Y j) (jhi Y j) n = 0 → T n = 0) (n : ℕ) :
    ‖(if Odd (n : ℤ) then T n else 0) - diffT c0 w n * ind (X0f Y j) (H0f Y j) n‖ ≤
      if 0 < n ∧ (n : ℝ) ≤ 15 * Y then vonMangoldt n - lam n else 0 := by
  rw [ind_X0f]
  by_cases hI : indI (jlo Y j) (jhi Y j) (n : ℤ) = 0
  · rw [hI, mul_zero, sub_zero, hT0 n hI]
    simp only [ite_self, norm_zero]
    split_ifs <;> first | exact vM_sub_lam_nonneg n | rfl
  · have hb := indI_pos hY j hI
    have hn1 := indI_mem hY j hI
    have hpos : 0 < n ∧ (n : ℝ) ≤ 15 * Y := ⟨by exact_mod_cast hn1, by push_cast at hb; linarith [hb.2]⟩
    rw [if_pos hpos, norm_indI_eq hI, mul_one]
    have dT : diffT c0 w (n : ℤ) = (vonMangoldt n : ℂ) - siegelModel c0 w n := by
      unfold diffT; rw [if_pos (by exact_mod_cast hn1)]; simp
    by_cases ho : Odd (n : ℤ)
    · rw [if_pos ho]
      rcases hT n ho hI with e | e
      · rw [e, dT]
        unfold wl
        simp only [Int.toNat_natCast]
        rw [show (lam n : ℂ) - siegelModel c0 w n - ((vonMangoldt n : ℂ) - siegelModel c0 w n) =
          -((vonMangoldt n - lam n : ℝ) : ℂ) by push_cast; ring]
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vM_sub_lam_nonneg n)]
      · rw [e, sub_self, norm_zero]; exact vM_sub_lam_nonneg n
    · rw [if_neg ho, zero_sub, norm_neg, dT]
      have ev : Even n := by
        have : ¬ Odd n := fun h => ho (by exact_mod_cast h)
        exact Nat.not_odd_iff_even.mp this
      rw [siegelModel_even c0 w hw n ev, sub_zero]
      have np : ¬ n.Prime := by
        intro hp
        have := hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp ev)
        rcases this with h | h
        · omega
        · subst h; push_cast at hb; linarith [hb.1]
      rw [vM_sub_lam_eq, if_neg np, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]

theorem norm_Wσ_le {z : ℕ} {Y : ℝ} (hY : 1 ≤ Y) (σ : Fin 4 × Fin 2 → Bool) (i : Fin 18) (n : ℤ) :
    ‖Wσ z Y σ i n‖ ≤ Real.log (15 * Y) + cz z := by
  have l0 : 0 ≤ Real.log (15 * Y) := Real.log_nonneg (by linarith)
  have c0 := cz_nonneg z
  unfold Wσ
  split_ifs
  · exact (norm_wl_indI hY i n).trans (by linarith)
  · rw [norm_mul]
    have h1 : ‖wc z n‖ ≤ cz z := by
      unfold wc; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Cz_nonneg _ _)]
      exact Cz_le z _
    have h2 := norm_indI_le (jlo Y i) (jhi Y i) n
    nlinarith [norm_nonneg (wc z n), norm_nonneg (indI (jlo Y i) (jhi Y i) n)]

theorem norm_Wm_le {z : ℕ} {w : ℝ} (hw : 3 ≤ w) (hz : z ≤ ⌊w⌋₊) {Y : ℝ} (hY : 1 ≤ Y)
    (σ : Fin 4 × Fin 2 → Bool) (i : Fin 18) (n : ℤ) :
    ‖Wm z ⌊w⌋₊ σ Y i n‖ ≤ Real.exp 1 * (1 + Real.log ⌊w⌋₊) ^ 3 + cz z := by
  have c0 := cz_nonneg z
  have e0 : 0 ≤ Real.exp 1 * (1 + Real.log ⌊w⌋₊) ^ 3 := by
    have : 0 ≤ 1 + Real.log ⌊w⌋₊ := by
      have := Real.log_natCast_nonneg ⌊w⌋₊; linarith
    positivity
  cases hj : lamForm σ i
  · rw [← Wσ_eq_Wm_off z _ hz Y hY σ i hj n]
    unfold Wσ; rw [hj]; simp only [Bool.false_eq_true, if_false]
    rw [norm_mul]
    have h1 : ‖wc z n‖ ≤ cz z := by
      unfold wc; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Cz_nonneg _ _)]
      exact Cz_le z _
    have h2 := norm_indI_le (jlo Y i) (jhi Y i) n
    nlinarith [norm_nonneg (wc z n), norm_nonneg (indI (jlo Y i) (jhi Y i) n)]
  · rw [Wm_on z w Y hY σ i hj n, norm_mul]
    have h1 : ‖(cramer w n.toNat : ℂ)‖ ≤ Real.exp 1 * (1 + Real.log ⌊w⌋₊) ^ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cramer_nonneg _ _)]
      exact cramer_le w hw _
    have h2 := norm_indI_le (jlo Y i) (jhi Y i) n
    nlinarith [norm_nonneg (cramer w n.toNat : ℂ), norm_nonneg (indI (jlo Y i) (jhi Y i) n)]

theorem hyb_bound (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (F : ℤ → ℂ) (B : ℝ)
    (hW : ∀ i n, ‖W i n‖ ≤ B) (hW' : ∀ i n, ‖W' i n‖ ≤ B) :
    ∀ i ≠ j, ∀ n, ‖hyb W W' j F i n‖ ≤ B := by
  intro i hi n; unfold hyb
  by_cases h1 : i < j
  · rw [if_pos h1]; exact hW' i n
  · rw [if_neg h1, if_neg hi]; exact hW i n

theorem hyb_supp {Y : ℝ} (hY : 1 ≤ Y) {N : ℕ} (hN : 15 * Y ≤ N) (W W' : Fin 18 → ℤ → ℂ)
    (j : Fin 18) (F : ℤ → ℂ)
    (hW : ∀ i n, indI (jlo Y i) (jhi Y i) n = 0 → W i n = 0)
    (hW' : ∀ i n, indI (jlo Y i) (jhi Y i) n = 0 → W' i n = 0)
    (hF : ∀ n, indI (jlo Y j) (jhi Y j) n = 0 → F n = 0) :
    ∀ i u, hyb W W' j F i u ≠ 0 → 0 ≤ u ∧ u < N := by
  intro i u hu
  have hI : indI (jlo Y i) (jhi Y i) u ≠ 0 := by
    intro h0; apply hu; unfold hyb; split_ifs with h1 h2
    · exact hW' i u h0
    · subst h2; exact hF u h0
    · exact hW i u h0
  have hb := indI_pos hY i hI
  have hn := indI_mem hY i hI
  refine ⟨by omega, ?_⟩
  have : (u : ℝ) < N := by linarith [hb.2]
  exact_mod_cast this

theorem Wσ_zero {z : ℕ} {Y : ℝ} (σ : Fin 4 × Fin 2 → Bool) (i : Fin 18) (n : ℤ)
    (h : indI (jlo Y i) (jhi Y i) n = 0) : Wσ z Y σ i n = 0 := by
  unfold Wσ; rw [h, mul_zero]

theorem Wm_zero {z R : ℕ} {Y : ℝ} (σ : Fin 4 × Fin 2 → Bool) (i : Fin 18) (n : ℤ)
    (h : indI (jlo Y i) (jhi Y i) n = 0) : Wm z R σ Y i n = 0 := by
  unfold Wm; rw [h, mul_zero]

theorem exists_in_J {Y : ℝ} (hY : 10 ≤ Y) (j : Fin 18) :
    ∃ n : ℤ, X0f Y j < n ∧ (n : ℝ) ≤ X0f Y j + H0f Y j := by
  refine ⟨⌈jlo Y j⌉, by unfold X0f; linarith, ?_⟩
  rw [show X0f Y j + H0f Y j = jhi Y j by unfold H0f; ring]
  have := Int.ceil_lt_add_one (jlo Y j)
  unfold jlo jhi at *
  split_ifs at * <;> linarith

/-- `|Lambda~_w(n)| <= 2 Lambda_w(n)` and `|Lambda(n) - Lambda~_w(n)| <= log n + 2 Lambda_w(n)`
on the interval of slot `j`. -/
theorem siegel_le {c0 w : ℝ} (hsc : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w n - cramer w n‖ ≤ cramer w n)
    (n : ℕ) (hn : 1 ≤ n) : ‖siegelModel c0 w n‖ ≤ 2 * cramer w n := by
  have := hsc n hn
  have h1 : ‖siegelModel c0 w n‖ ≤ ‖siegelModel c0 w n - cramer w n‖ + ‖(cramer w n : ℂ)‖ := by
    have := norm_add_le (siegelModel c0 w n - cramer w n) (cramer w n : ℂ)
    rwa [sub_add_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cramer_nonneg _ _)] at h1
  linarith

/-- The target slot function of step A. -/
noncomputable def TAf (c0 w Y : ℝ) (j : Fin 18) (n : ℤ) : ℂ :=
  (wl n - siegelModel c0 w n.toNat) * indI (jlo Y j) (jhi Y j) n

/-- The Siegel slot function. -/
noncomputable def TSf (c0 w Y : ℝ) (j : Fin 18) (n : ℤ) : ℂ :=
  (siegelModel c0 w n.toNat - (cramer w n.toNat : ℂ)) * indI (jlo Y j) (jhi Y j) n

set_option maxHeartbeats 1000000 in
/-- One prime slot of step A, with the bounds as hypotheses. -/
theorem stepA_slot {P N : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (hPN : 20 * N < P) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (z : ℕ) (Y : ℝ) (hY : 10 ≤ Y) (hYN : 15 * Y ≤ N) (σ : Fin 4 × Fin 2 → Bool) (c0 w : ℝ)
    (hw : 3 ≤ w) (hz : z ≤ ⌊w⌋₊) (c : ℝ) (hc : 0 ≤ c)
    (hT : ∀ j, normI 17 (X0f Y j) (H0f Y j) (diffT c0 w) ≤ c)
    (BA Bt s : ℝ) (hBA : 1 ≤ BA) (hBt : 1 ≤ Bt) (hs0 : 0 ≤ s)
    (hWσ : ∀ i n, ‖Wσ z Y σ i n‖ ≤ BA) (hWm : ∀ i n, ‖Wm z ⌊w⌋₊ σ Y i n‖ ≤ BA)
    (j : Fin 18)
    (hTA : ∀ n, ‖TAf c0 w Y j n‖ ≤ Bt)
    (hD : ∀ n, ‖diffT c0 w n * ind (X0f Y j) (H0f Y j) n‖ ≤ Bt)
    (hTS : ∀ n, ‖TSf c0 w Y j n‖ ≤ s) :
    ‖Ssum Δ N (hyb (Wσ z Y σ) (Wm z ⌊w⌋₊ σ Y) j (fun n => Wσ z Y σ j n - Wm z ⌊w⌋₊ σ Y j n))‖ ≤
      (P : ℝ) ^ 7 * BA ^ 17 * (c ^ (2 ^ 17) + 2 ^ 17 * (max Bt Bt) ^ (2 ^ 17) *
          ((2 * √(15 * Y) * Real.log (15 * Y)) / P)) ^ (1 / 2 ^ 17 : ℝ) +
        (2 * N + 1) ^ 6 * (BA ^ 17 * Bt) + (2 * N + 1) ^ 7 * (BA ^ 17 * s) := by
  have hY1 : 1 ≤ Y := by linarith
  cases hj : lamForm σ j
  · rw [Ssum_slot_congr _ _ _ _ _ _ (fun _ => 0)
      (fun n => by rw [Wσ_eq_Wm_off z _ hz Y hY1 σ j hj n, sub_self]), Ssum_slot_zero, norm_zero]
    have l0 : 0 ≤ Real.log (15 * Y) := Real.log_nonneg (by linarith)
    have hb : 0 ≤ c ^ (2 ^ 17) + 2 ^ 17 * (max Bt Bt) ^ (2 ^ 17) *
        ((2 * √(15 * Y) * Real.log (15 * Y)) / P) :=
      add_nonneg (pow_nonneg hc _) (mul_nonneg (by positivity)
        (div_nonneg (mul_nonneg (by positivity) l0) (by positivity)))
    have := Real.rpow_nonneg hb (1 / 2 ^ 17 : ℝ)
    have : (0 : ℝ) ≤ BA := by linarith
    positivity
  · have hsplit : ∀ n, Wσ z Y σ j n - Wm z ⌊w⌋₊ σ Y j n = TAf c0 w Y j n + TSf c0 w Y j n := by
      intro n
      rw [Wm_on z w Y hY1 σ j hj n]
      simp only [Wσ, hj, if_true, TAf, TSf]; ring
    rw [Ssum_slot_congr _ _ _ _ _ _ _ hsplit, Ssum_slot_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact slot_bound hP2 hPN Δ hΔ _ j
          (hyb_supp hY1 hYN _ _ j _ (fun i n h => Wσ_zero σ i n h) (fun i n h => Wm_zero σ i n h)
            (fun n h => by simp only [TAf, h, mul_zero]))
          BA Bt hBA (hyb_bound _ _ j _ BA hWσ hWm) hBt
          (fun u => by simp only [hyb, lt_irrefl, if_false, if_true]; exact hTA u)
          (diffT c0 w) (X0f Y j) (H0f Y j) c (2 * √(15 * Y) * Real.log (15 * Y)) Bt hc hBt
          (fun n hn => by
            have hI : indI (jlo Y j) (jhi Y j) n ≠ 0 := by
              rw [← ind_X0f]; unfold ind; rw [if_pos hn]; exact one_ne_zero
            have hb := indI_pos hY1 j hI
            have hn1 := indI_mem hY1 j hI
            refine ⟨by omega, ?_⟩
            have : (n : ℝ) < N := by linarith [hb.2]
            exact_mod_cast this)
          (exists_in_J hY j) (hT j) hD
          (by
            have := sparse_sum P (15 * Y) (by linarith)
              (fun n => (if Odd n then TAf c0 w Y j n else 0) - diffT c0 w n * ind (X0f Y j) (H0f Y j) n)
              (fun n => S0_point hY1 j c0 w (by linarith) (TAf c0 w Y j)
                (fun n _ hI => Or.inl (by simp only [TAf]; rw [norm_indI_eq hI, mul_one]))
                (fun n h => by simp only [TAf, h, mul_zero]) n)
            simpa only [hyb, lt_irrefl, if_false, if_true] using this)
    · exact Ssum_triv Δ N _ j BA s (by linarith) (hyb_bound _ _ j _ BA hWσ hWm)
        (fun n => by simp only [hyb, lt_irrefl, if_false, if_true]; exact hTS n)

/-- The Teravainen slot function `(Lambda - Lambda~_w) 1_J`. -/
noncomputable def TDf (c0 w Y : ℝ) (j : Fin 18) (n : ℤ) : ℂ :=
  diffT c0 w n * indI (jlo Y j) (jhi Y j) n

set_option maxHeartbeats 1000000 in
/-- A Teravainen slot: the generalized von Neumann bound for `TDf`. -/
theorem TD_slot {P N : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (hPN : 20 * N < P) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (Y : ℝ) (hY : 10 ≤ Y) (hYN : 15 * Y ≤ N) (c0 w : ℝ) (hw : 3 ≤ w) (c : ℝ) (hc : 0 ≤ c)
    (hT : ∀ j, normI 17 (X0f Y j) (H0f Y j) (diffT c0 w) ≤ c)
    (W W' : Fin 18 → ℤ → ℂ) (BB Bt : ℝ) (hBB : 1 ≤ BB) (hBt : 1 ≤ Bt)
    (hW : ∀ i n, ‖W i n‖ ≤ BB) (hW' : ∀ i n, ‖W' i n‖ ≤ BB)
    (hWz : ∀ i n, indI (jlo Y i) (jhi Y i) n = 0 → W i n = 0)
    (hWz' : ∀ i n, indI (jlo Y i) (jhi Y i) n = 0 → W' i n = 0) (j : Fin 18)
    (hTD : ∀ n, ‖TDf c0 w Y j n‖ ≤ Bt)
    (hD : ∀ n, ‖diffT c0 w n * ind (X0f Y j) (H0f Y j) n‖ ≤ Bt) :
    ‖Ssum Δ N (hyb W W' j (TDf c0 w Y j))‖ ≤
      (P : ℝ) ^ 7 * BB ^ 17 * (c ^ (2 ^ 17) + 2 ^ 17 * (max Bt Bt) ^ (2 ^ 17) *
          ((2 * √(15 * Y) * Real.log (15 * Y)) / P)) ^ (1 / 2 ^ 17 : ℝ) +
        (2 * N + 1) ^ 6 * (BB ^ 17 * Bt) := by
  have hY1 : 1 ≤ Y := by linarith
  exact slot_bound hP2 hPN Δ hΔ _ j
    (hyb_supp hY1 hYN _ _ j _ hWz hWz' (fun n h => by simp only [TDf, h, mul_zero]))
    BB Bt hBB (hyb_bound _ _ j _ BB hW hW') hBt
    (fun u => by simp only [hyb, lt_irrefl, if_false, if_true]; exact hTD u)
    (diffT c0 w) (X0f Y j) (H0f Y j) c (2 * √(15 * Y) * Real.log (15 * Y)) Bt hc hBt
    (fun n hn => by
      have hI : indI (jlo Y j) (jhi Y j) n ≠ 0 := by
        rw [← ind_X0f]; unfold ind; rw [if_pos hn]; exact one_ne_zero
      have hb := indI_pos hY1 j hI
      have hn1 := indI_mem hY1 j hI
      refine ⟨by omega, ?_⟩
      have : (n : ℝ) < N := by linarith [hb.2]
      exact_mod_cast this)
    (exists_in_J hY j) (hT j) hD
    (by
      have := sparse_sum P (15 * Y) (by linarith)
        (fun n => (if Odd n then TDf c0 w Y j n else 0) - diffT c0 w n * ind (X0f Y j) (H0f Y j) n)
        (fun n => S0_point hY1 j c0 w (by linarith) (TDf c0 w Y j)
          (fun n _ hI => Or.inr (by simp only [TDf]; rw [norm_indI_eq hI, mul_one]))
          (fun n h => by simp only [TDf, h, mul_zero]) n)
      simpa only [hyb, lt_irrefl, if_false, if_true] using this)

set_option maxHeartbeats 1000000 in
/-- One prime slot of step B. -/
theorem stepB_slot {P N : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (hPN : 20 * N < P) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (z : ℕ) (Y : ℝ) (hY : 10 ≤ Y) (hYN : 15 * Y ≤ N) (σ : Fin 4 × Fin 2 → Bool) (c0 w1 w2 : ℝ)
    (hw1 : 3 ≤ w1) (hw2 : 3 ≤ w2) (hz1 : z ≤ ⌊w1⌋₊) (hz2 : z ≤ ⌊w2⌋₊) (c1 c2 : ℝ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hT1 : ∀ j, normI 17 (X0f Y j) (H0f Y j) (diffT c0 w1) ≤ c1)
    (hT2 : ∀ j, normI 17 (X0f Y j) (H0f Y j) (diffT c0 w2) ≤ c2)
    (BB Bt s1 s2 : ℝ) (hBB : 1 ≤ BB) (hBt : 1 ≤ Bt) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hW1 : ∀ i n, ‖Wm z ⌊w1⌋₊ σ Y i n‖ ≤ BB) (hW2 : ∀ i n, ‖Wm z ⌊w2⌋₊ σ Y i n‖ ≤ BB)
    (j : Fin 18)
    (hTD1 : ∀ n, ‖TDf c0 w1 Y j n‖ ≤ Bt) (hTD2 : ∀ n, ‖TDf c0 w2 Y j n‖ ≤ Bt)
    (hD1 : ∀ n, ‖diffT c0 w1 n * ind (X0f Y j) (H0f Y j) n‖ ≤ Bt)
    (hD2 : ∀ n, ‖diffT c0 w2 n * ind (X0f Y j) (H0f Y j) n‖ ≤ Bt)
    (hTS1 : ∀ n, ‖TSf c0 w1 Y j n‖ ≤ s1) (hTS2 : ∀ n, ‖TSf c0 w2 Y j n‖ ≤ s2) :
    ‖Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j
        (fun n => Wm z ⌊w1⌋₊ σ Y j n - Wm z ⌊w2⌋₊ σ Y j n))‖ ≤
      ((P : ℝ) ^ 7 * BB ^ 17 * (c2 ^ (2 ^ 17) + 2 ^ 17 * (max Bt Bt) ^ (2 ^ 17) *
          ((2 * √(15 * Y) * Real.log (15 * Y)) / P)) ^ (1 / 2 ^ 17 : ℝ) +
        (2 * N + 1) ^ 6 * (BB ^ 17 * Bt)) +
      ((P : ℝ) ^ 7 * BB ^ 17 * (c1 ^ (2 ^ 17) + 2 ^ 17 * (max Bt Bt) ^ (2 ^ 17) *
          ((2 * √(15 * Y) * Real.log (15 * Y)) / P)) ^ (1 / 2 ^ 17 : ℝ) +
        (2 * N + 1) ^ 6 * (BB ^ 17 * Bt)) +
      (2 * N + 1) ^ 7 * (BB ^ 17 * s2) + (2 * N + 1) ^ 7 * (BB ^ 17 * s1) := by
  have hY1 : 1 ≤ Y := by linarith
  have hz' : z ≤ ⌊w1⌋₊ := hz1
  have WZ1 : ∀ i n, indI (jlo Y i) (jhi Y i) n = 0 → Wm z ⌊w1⌋₊ σ Y i n = 0 :=
    fun i n h => Wm_zero σ i n h
  have WZ2 : ∀ i n, indI (jlo Y i) (jhi Y i) n = 0 → Wm z ⌊w2⌋₊ σ Y i n = 0 :=
    fun i n h => Wm_zero σ i n h
  have e1 := TD_slot hP2 hPN Δ hΔ Y hY hYN c0 w2 hw2 c2 hc2 hT2 _ _ BB Bt hBB hBt hW1 hW2 WZ1 WZ2
    j hTD2 hD2
  have e2 := TD_slot hP2 hPN Δ hΔ Y hY hYN c0 w1 hw1 c1 hc1 hT1 _ _ BB Bt hBB hBt hW1 hW2 WZ1 WZ2
    j hTD1 hD1
  have e3 := Ssum_triv Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w2 Y j)) j BB s2
    (by linarith) (hyb_bound _ _ j _ BB hW1 hW2)
    (fun n => by simp only [hyb, lt_irrefl, if_false, if_true]; exact hTS2 n)
  have e4 := Ssum_triv Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w1 Y j)) j BB s1
    (by linarith) (hyb_bound _ _ j _ BB hW1 hW2)
    (fun n => by simp only [hyb, lt_irrefl, if_false, if_true]; exact hTS1 n)
  have tot0 : 0 ≤ ((P : ℝ) ^ 7 * BB ^ 17 * (c2 ^ (2 ^ 17) + 2 ^ 17 * (max Bt Bt) ^ (2 ^ 17) *
          ((2 * √(15 * Y) * Real.log (15 * Y)) / P)) ^ (1 / 2 ^ 17 : ℝ) +
        (2 * N + 1) ^ 6 * (BB ^ 17 * Bt)) +
      ((P : ℝ) ^ 7 * BB ^ 17 * (c1 ^ (2 ^ 17) + 2 ^ 17 * (max Bt Bt) ^ (2 ^ 17) *
          ((2 * √(15 * Y) * Real.log (15 * Y)) / P)) ^ (1 / 2 ^ 17 : ℝ) +
        (2 * N + 1) ^ 6 * (BB ^ 17 * Bt)) +
      (2 * N + 1) ^ 7 * (BB ^ 17 * s2) + (2 * N + 1) ^ 7 * (BB ^ 17 * s1) :=
    le_trans (norm_nonneg _) (le_trans e1 (by linarith [norm_nonneg (Ssum Δ N
      (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TDf c0 w1 Y j))), norm_nonneg (Ssum Δ N
      (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w1 Y j))), norm_nonneg (Ssum Δ N
      (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w2 Y j)))]))
  cases hj : lamForm σ j
  · rw [Ssum_slot_congr _ _ _ _ _ _ (fun _ => 0) (fun n => by
      rw [← Wσ_eq_Wm_off z _ hz1 Y hY1 σ j hj n, ← Wσ_eq_Wm_off z _ hz2 Y hY1 σ j hj n, sub_self]),
      Ssum_slot_zero, norm_zero]
    exact tot0
  · have hsplit : ∀ n, Wm z ⌊w1⌋₊ σ Y j n - Wm z ⌊w2⌋₊ σ Y j n =
        (TDf c0 w2 Y j n + -TDf c0 w1 Y j n) + (TSf c0 w2 Y j n + -TSf c0 w1 Y j n) := by
      intro n
      rw [Wm_on z w1 Y hY1 σ j hj n, Wm_on z w2 Y hY1 σ j hj n]
      by_cases hI : indI (jlo Y j) (jhi Y j) n = 0
      · simp only [TDf, TSf, hI, mul_zero]; ring
      · have hn := indI_mem hY1 j hI
        simp only [TDf, TSf, diffT, if_pos (show 0 < n by omega)]; ring
    rw [Ssum_slot_congr _ _ _ _ _ _ _ hsplit, Ssum_slot_add, Ssum_slot_add, Ssum_slot_add,
      Ssum_slot_neg, Ssum_slot_neg]
    calc ‖Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TDf c0 w2 Y j)) +
          -Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TDf c0 w1 Y j)) +
          (Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w2 Y j)) +
          -Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w1 Y j)))‖
        ≤ ‖Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TDf c0 w2 Y j))‖ +
          ‖Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TDf c0 w1 Y j))‖ +
          ‖Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w2 Y j))‖ +
          ‖Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w1 Y j))‖ := by
          refine (norm_add_le _ _).trans ?_
          have a := norm_add_le (Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TDf c0 w2 Y j)))
            (-Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TDf c0 w1 Y j)))
          have b := norm_add_le (Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w2 Y j)))
            (-Ssum Δ N (hyb (Wm z ⌊w1⌋₊ σ Y) (Wm z ⌊w2⌋₊ σ Y) j (TSf c0 w1 Y j)))
          rw [norm_neg] at a b
          linarith
      _ ≤ _ := by linarith

end Review.Lemma1
