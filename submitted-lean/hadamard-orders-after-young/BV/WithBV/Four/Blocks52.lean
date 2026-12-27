/- Source: claude-review-four, Young/Review/Blocks52.lean. -/
import WithBV.Four.Young52

/-!
# One-variable sums from Young's Lemma 5.2

(eq:four-L) and (eq:four-v) of four-second.tex at modulus one:
* `blockL`: `sum_{L != z} λ(L-1) λ(2L-2v-1) G(L-z)^J << Y` for `2v-1` prime;
* `blockV`: `sum_{v != z} λ(2v-1) G(v-z)^J << Y`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem tendsto_Yof : Tendsto Yof atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp tendsto_log_atTop)

theorem lam_eq {m : ℕ} (h : lam m ≠ 0) : lam m = log m := by
  unfold lam at *; split at h
  · rename_i hp; rw [if_pos hp]
  · exact absurd rfl h

theorem Gz_two : Gz 2 = 3 := by
  unfold Gz Gf
  rw [show (2:ℤ).natAbs = 2 from rfl, Nat.prime_two.primeFactors, prod_singleton]; norm_num

/-- (eq:four-L) at modulus one. -/
theorem blockL (h52 : YoungLemma52) (J : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ v ∈ Vs (Yof X), (2*v-1).Prime → ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Yof X →
      ∑ L ∈ (Ls (Yof X)).filter (fun L : ℕ => (L:ℤ) ≠ z),
        lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - z) ^ J ≤ A * Yof X := by
  obtain ⟨A, κ, hA, ev⟩ := h52 41 3 (by norm_num) (by norm_num) J
  refine ⟨36 * A, by positivity, ?_⟩
  filter_upwards [tendsto_Yof.eventually ev, tendsto_Yof.eventually (eventually_ge_atTop (exp 4))]
    with X ev big v hv pv z hz
  set Y := Yof X
  have Y0 : 0 < Y := Yof_pos X
  have lY : 4 ≤ log Y := by simpa using log_le_log (exp_pos _) big
  have Y8 : (8:ℝ) ≤ Y := by
    have : (8:ℝ) ≤ exp 4 := by
      have := quadratic_le_exp_of_nonneg (x := (4:ℝ)) (by norm_num); linarith
    linarith
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp hv
  -- the polynomials L - 1 and 2L - 2v - 1
  set a : Fin 2 → ℤ := ![1, 2]
  set b : Fin 2 → ℤ := ![-1, -(2*v+1)]
  have ha : ∀ i, a i = 1 ∨ a i = 2 := by intro i; fin_cases i <;> simp [a]
  have v1' : 1 ≤ v := by
    have : (1:ℝ) ≤ v := by linarith
    exact_mod_cast this
  have hdet : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    have : a 0 * b 1 - a 1 * b 0 = 1 - 2*(v:ℤ) := by simp [a, b]; ring
    rw [this]; omega
  have m1 : ((1:ℕ):ℝ) ≤ Y ^ (1/5:ℝ) := by
    simpa using one_le_rpow (by linarith) (by norm_num)
  have key := ev 2 a b (Or.inr rfl) ha (fun _ => hdet) 1 0 z le_rfl m1 hz
  -- G(K) ≤ 9
  have hK : Gz (Kof 2 a b) ≤ 9 := by
    have e : Kof 2 a b = -2 * ((2*v-1 : ℕ) : ℤ) := by
      simp [Kof, a, b]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    calc Gz (-2 * ((2*v-1 : ℕ) : ℤ)) ≤ Gz (-2) * Gz ((2*v-1 : ℕ) : ℤ) := Gz_mul_le _ _
      _ ≤ 3 * 3 := by
          rw [Gz_neg, Gz_two]
          exact mul_le_mul_of_nonneg_left (Gz_prime_le pv) (by norm_num)
      _ = 9 := by norm_num
  have G1 : Gz ((1:ℕ):ℤ) = 1 := by simp [Gz, Gf]
  rw [G1, one_pow, mul_one] at key
  -- compare our sum with the lemma's
  set S := (Icc (-⌊41*Y⌋) ⌊41*Y⌋).filter (fun x : ℤ => x ≡ 0 [ZMOD (1:ℕ)] ∧ x ≠ z ∧
      ∀ i : Fin 2, (i : ℕ) < 2 → (a i * x + b i).natAbs.Prime ∧ 3 * Y ≤ a i * x + b i)
  have l8 : log (8*Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num) Y0.ne']
    have : log (8:ℝ) ≤ log Y := log_le_log (by norm_num) Y8
    linarith
  have bound : ∀ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
      lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - z) ^ J ≤
        (2 * log Y)^2 * (if (L:ℤ) ∈ S then Gz ((L:ℤ) - z) ^ J else 0) := by
    intro L hL
    obtain ⟨hLs, hLz⟩ := mem_filter.mp hL
    obtain ⟨hr, L1, L2, -⟩ := mem_filter.mp hLs
    have G0 : 0 ≤ Gz ((L:ℤ) - z) ^ J := pow_nonneg (le_trans zero_le_one (Gz_one_le _)) _
    by_cases hp : lam (L-1) ≠ 0 ∧ lam (2*L-2*v-1) ≠ 0
    · have p1 := prime_of_lam_ne hp.1
      have p2 := prime_of_lam_ne hp.2
      have vL : v < L := by
        have : (v:ℝ) < L := by linarith
        exact_mod_cast this
      have mem : (L:ℤ) ∈ S := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, Int.modEq_one, hLz, fun i hi => ?_⟩
        · have : (0:ℤ) ≤ ⌊41*Y⌋ := Int.floor_nonneg.mpr (by positivity)
          omega
        · exact Int.le_floor.mpr (by push_cast; linarith)
        · have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          rcases hi01 with rfl | rfl
          · simp only [a, b, Matrix.cons_val_zero, one_mul]
            refine ⟨?_, ?_⟩
            · have : ((L:ℤ) + -1).natAbs = L - 1 := by omega
              rw [this]; exact p1
            · push_cast; linarith
          · simp only [a, b, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
            refine ⟨?_, ?_⟩
            · have : (2 * (L:ℤ) + -(2*v+1)).natAbs = 2*L-2*v-1 := by omega
              rw [this]; exact p2
            · push_cast; linarith
      rw [if_pos mem]
      have b1 : lam (L-1) ≤ 2 * log Y := by
        refine (lam_le (by linarith) (M := 8*Y) ?_).trans l8
        have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
        linarith
      have b2 : lam (2*L-2*v-1) ≤ 2 * log Y := by
        refine (lam_le (by linarith) (M := 8*Y) ?_).trans l8
        have : ((2*L-2*v-1:ℕ):ℝ) ≤ 2*L - 2*v := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
        linarith
      have := lam_nonneg (L-1); have := lam_nonneg (2*L-2*v-1)
      calc lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - z) ^ J
          ≤ (2 * log Y) * (2 * log Y) * Gz ((L:ℤ) - z) ^ J := by gcongr
        _ = (2 * log Y)^2 * Gz ((L:ℤ) - z) ^ J := by ring
    · have : lam (L-1) * lam (2*L-2*v-1) = 0 := by
        by_contra h; push_neg at hp
        rcases mul_ne_zero_iff.mp h with ⟨h1, h2⟩
        exact h2 (hp h1)
      rw [this, zero_mul]
      exact mul_nonneg (by positivity) (by split <;> [exact G0; exact le_rfl])
  have inj : ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
      (if (L:ℤ) ∈ S then Gz ((L:ℤ) - z) ^ J else 0) ≤ ∑ x ∈ S, Gz (x - z) ^ J := by
    rw [← sum_filter]
    rw [← sum_image (f := fun x : ℤ => Gz (x - z) ^ J) (fun a _ b _ h => by exact_mod_cast h)]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨L, hL, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hL).2)
      fun x _ _ => pow_nonneg (le_trans zero_le_one (Gz_one_le _)) _
  calc _ ≤ ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
        (2 * log Y)^2 * (if (L:ℤ) ∈ S then Gz ((L:ℤ) - z) ^ J else 0) := sum_le_sum bound
    _ = (2 * log Y)^2 * ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
        (if (L:ℤ) ∈ S then Gz ((L:ℤ) - z) ^ J else 0) := (mul_sum ..).symm
    _ ≤ (2 * log Y)^2 * (A * Y / ((1:ℕ) * log Y ^ 2) * Gz (Kof 2 a b)) :=
        mul_le_mul_of_nonneg_left (inj.trans key) (by positivity)
    _ ≤ (2 * log Y)^2 * (A * Y / ((1:ℕ) * log Y ^ 2) * 9) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hK (by positivity)
    _ = 36 * A * Y := by field_simp; ring

/-- (eq:four-v) at modulus one. -/
theorem blockV (h52 : YoungLemma52) (J : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Yof X →
      ∑ v ∈ (Vs (Yof X)).filter (fun v : ℕ => (v:ℤ) ≠ z),
        lam (2*v-1) * Gz ((v:ℤ) - z) ^ J ≤ A * Yof X := by
  obtain ⟨A, κ, hA, ev⟩ := h52 41 3 (by norm_num) (by norm_num) J
  refine ⟨6 * A, by positivity, ?_⟩
  filter_upwards [tendsto_Yof.eventually ev, tendsto_Yof.eventually (eventually_ge_atTop (exp 4))]
    with X ev big z hz
  set Y := Yof X
  have Y0 : 0 < Y := Yof_pos X
  have lY : 4 ≤ log Y := by simpa using log_le_log (exp_pos _) big
  have Y16 : (11:ℝ) ≤ Y := by
    have : (11:ℝ) ≤ exp 4 := by
      have := quadratic_le_exp_of_nonneg (x := (4:ℝ)) (by norm_num); linarith
    linarith
  set a : Fin 2 → ℤ := ![2, 1]
  set b : Fin 2 → ℤ := ![-1, 0]
  have ha : ∀ i, a i = 1 ∨ a i = 2 := by intro i; fin_cases i <;> simp [a]
  have m1 : ((1:ℕ):ℝ) ≤ Y ^ (1/5:ℝ) := by
    simpa using one_le_rpow (by linarith) (by norm_num)
  have key := ev 1 a b (Or.inl rfl) ha (fun h => absurd h (by norm_num)) 1 0 z le_rfl m1 hz
  have hK : Gz (Kof 1 a b) = 3 := by simp [Kof, a]; exact Gz_two
  have G1 : Gz ((1:ℕ):ℤ) = 1 := by simp [Gz, Gf]
  rw [G1, one_pow, mul_one, hK] at key
  set S := (Icc (-⌊41*Y⌋) ⌊41*Y⌋).filter (fun x : ℤ => x ≡ 0 [ZMOD (1:ℕ)] ∧ x ≠ z ∧
      ∀ i : Fin 2, (i : ℕ) < 1 → (a i * x + b i).natAbs.Prime ∧ 3 * Y ≤ a i * x + b i)
  have l11 : log (11*Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num) Y0.ne']
    have : log (11:ℝ) ≤ log Y := log_le_log (by norm_num) (by linarith)
    linarith
  have bound : ∀ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z),
      lam (2*v-1) * Gz ((v:ℤ) - z) ^ J ≤
        (2 * log Y) * (if (v:ℤ) ∈ S then Gz ((v:ℤ) - z) ^ J else 0) := by
    intro v hv
    obtain ⟨hVs, hvz⟩ := mem_filter.mp hv
    obtain ⟨hr, v1, v2, -⟩ := mem_filter.mp hVs
    have G0 : 0 ≤ Gz ((v:ℤ) - z) ^ J := pow_nonneg (le_trans zero_le_one (Gz_one_le _)) _
    by_cases hp : lam (2*v-1) ≠ 0
    · have p1 := prime_of_lam_ne hp
      have v1' : 1 ≤ v := by
        have : (1:ℝ) ≤ v := by linarith
        exact_mod_cast this
      have mem : (v:ℤ) ∈ S := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, Int.modEq_one, hvz, fun i hi => ?_⟩
        · have : (0:ℤ) ≤ ⌊41*Y⌋ := Int.floor_nonneg.mpr (by positivity)
          omega
        · exact Int.le_floor.mpr (by push_cast; linarith)
        · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          subst hi0
          simp only [a, b, Matrix.cons_val_zero]
          refine ⟨?_, ?_⟩
          · have : (2 * (v:ℤ) + -1).natAbs = 2*v-1 := by omega
            rw [this]; exact p1
          · push_cast; linarith
      rw [if_pos mem]
      have b1 : lam (2*v-1) ≤ 2 * log Y := by
        refine (lam_le (by linarith) (M := 11*Y) ?_).trans l11
        have : ((2*v-1:ℕ):ℝ) ≤ 2*v := by exact_mod_cast (show 2*v-1 ≤ 2*v by omega)
        linarith
      exact mul_le_mul_of_nonneg_right b1 G0
    · push_neg at hp
      rw [hp, zero_mul]
      exact mul_nonneg (by positivity) (by split <;> [exact G0; exact le_rfl])
  have inj : ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z),
      (if (v:ℤ) ∈ S then Gz ((v:ℤ) - z) ^ J else 0) ≤ ∑ x ∈ S, Gz (x - z) ^ J := by
    rw [← sum_filter]
    rw [← sum_image (f := fun x : ℤ => Gz (x - z) ^ J) (fun a _ b _ h => by exact_mod_cast h)]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨L, hL, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hL).2)
      fun x _ _ => pow_nonneg (le_trans zero_le_one (Gz_one_le _)) _
  calc _ ≤ ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z),
        (2 * log Y) * (if (v:ℤ) ∈ S then Gz ((v:ℤ) - z) ^ J else 0) := sum_le_sum bound
    _ = (2 * log Y) * ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z),
        (if (v:ℤ) ∈ S then Gz ((v:ℤ) - z) ^ J else 0) := (mul_sum ..).symm
    _ ≤ (2 * log Y) * (A * Y / ((1:ℕ) * log Y ^ 1) * 3) :=
        mul_le_mul_of_nonneg_left (inj.trans key) (by positivity)
    _ = 6 * A * Y := by field_simp; ring

/-- (eq:four-L) at modulus `h`, unweighted (`J = 0`), class `0`. -/
theorem blockLm (h52 : YoungLemma52) : ∃ (A : ℝ) (κ : ℕ), 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ v ∈ Vs (Yof X), (2*v-1).Prime → ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ Yof X ^ (1/5:ℝ) →
      ∑ L ∈ (Ls (Yof X)).filter (fun L : ℕ => h ∣ L),
        lam (L-1) * lam (2*L-2*v-1) ≤ A * (Yof X / h) * Gz h ^ κ := by
  obtain ⟨A, κ, hA, ev⟩ := h52 41 3 (by norm_num) (by norm_num) 0
  refine ⟨36 * A, κ, by positivity, ?_⟩
  filter_upwards [tendsto_Yof.eventually ev, tendsto_Yof.eventually (eventually_ge_atTop (exp 4))]
    with X ev big v hv pv h h1 hY5
  set Y := Yof X
  have Y0 : 0 < Y := Yof_pos X
  have lY : 4 ≤ log Y := by simpa using log_le_log (exp_pos _) big
  have Y8 : (8:ℝ) ≤ Y := by
    have : (8:ℝ) ≤ exp 4 := by
      have := quadratic_le_exp_of_nonneg (x := (4:ℝ)) (by norm_num); linarith
    linarith
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp hv
  set a : Fin 2 → ℤ := ![1, 2]
  set b : Fin 2 → ℤ := ![-1, -(2*v+1)]
  have ha : ∀ i, a i = 1 ∨ a i = 2 := by intro i; fin_cases i <;> simp [a]
  have v1' : 1 ≤ v := by
    have : (1:ℝ) ≤ v := by linarith
    exact_mod_cast this
  have hdet : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    have : a 0 * b 1 - a 1 * b 0 = 1 - 2*(v:ℤ) := by simp [a, b]; ring
    rw [this]; omega
  have hz : |((-1:ℤ):ℝ)| ≤ 41 * Y := by norm_num; linarith
  have key := ev 2 a b (Or.inr rfl) ha (fun _ => hdet) h 0 (-1) h1 hY5 hz
  have hK : Gz (Kof 2 a b) ≤ 9 := by
    have e : Kof 2 a b = -2 * ((2*v-1 : ℕ) : ℤ) := by
      simp [Kof, a, b]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    calc Gz (-2 * ((2*v-1 : ℕ) : ℤ)) ≤ Gz (-2) * Gz ((2*v-1 : ℕ) : ℤ) := Gz_mul_le _ _
      _ ≤ 3 * 3 := by
          rw [Gz_neg, Gz_two]
          exact mul_le_mul_of_nonneg_left (Gz_prime_le pv) (by norm_num)
      _ = 9 := by norm_num
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one] at key
  set S := (Icc (-⌊41*Y⌋) ⌊41*Y⌋).filter (fun x : ℤ => x ≡ 0 [ZMOD (h:ℕ)] ∧ x ≠ -1 ∧
      ∀ i : Fin 2, (i : ℕ) < 2 → (a i * x + b i).natAbs.Prime ∧ 3 * Y ≤ a i * x + b i)
  have l8 : log (8*Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num) Y0.ne']
    have : log (8:ℝ) ≤ log Y := log_le_log (by norm_num) Y8
    linarith
  have bound : ∀ L ∈ (Ls Y).filter (fun L : ℕ => h ∣ L),
      lam (L-1) * lam (2*L-2*v-1) ≤ (2 * log Y)^2 * (if (L:ℤ) ∈ S then 1 else 0) := by
    intro L hL
    obtain ⟨hLs, hLh⟩ := mem_filter.mp hL
    obtain ⟨hr, L1, L2, -⟩ := mem_filter.mp hLs
    by_cases hp : lam (L-1) ≠ 0 ∧ lam (2*L-2*v-1) ≠ 0
    · have p1 := prime_of_lam_ne hp.1
      have p2 := prime_of_lam_ne hp.2
      have vL : v < L := by
        have : (v:ℝ) < L := by linarith
        exact_mod_cast this
      have mem : (L:ℤ) ∈ S := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, by omega, fun i hi => ?_⟩
        · have : (0:ℤ) ≤ ⌊41*Y⌋ := Int.floor_nonneg.mpr (by positivity)
          omega
        · exact Int.le_floor.mpr (by push_cast; linarith)
        · exact Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hLh)
        · have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
          rcases hi01 with rfl | rfl
          · simp only [a, b, Matrix.cons_val_zero, one_mul]
            refine ⟨?_, ?_⟩
            · have : ((L:ℤ) + -1).natAbs = L - 1 := by omega
              rw [this]; exact p1
            · push_cast; linarith
          · simp only [a, b, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
            refine ⟨?_, ?_⟩
            · have : (2 * (L:ℤ) + -(2*v+1)).natAbs = 2*L-2*v-1 := by omega
              rw [this]; exact p2
            · push_cast; linarith
      rw [if_pos mem, mul_one]
      have b1 : lam (L-1) ≤ 2 * log Y := by
        refine (lam_le (by linarith) (M := 8*Y) ?_).trans l8
        have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
        linarith
      have b2 : lam (2*L-2*v-1) ≤ 2 * log Y := by
        refine (lam_le (by linarith) (M := 8*Y) ?_).trans l8
        have : ((2*L-2*v-1:ℕ):ℝ) ≤ 2*L - 2*v := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
        linarith
      have := lam_nonneg (L-1); have := lam_nonneg (2*L-2*v-1)
      nlinarith
    · have : lam (L-1) * lam (2*L-2*v-1) = 0 := by
        by_contra hc; push_neg at hp
        rcases mul_ne_zero_iff.mp hc with ⟨h1, h2⟩
        exact h2 (hp h1)
      rw [this]
      exact mul_nonneg (by positivity) (by split <;> norm_num)
  have inj : ∑ L ∈ (Ls Y).filter (fun L : ℕ => h ∣ L), (if (L:ℤ) ∈ S then (1:ℝ) else 0) ≤
      S.card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have c := card_le_card_of_injOn (fun L : ℕ => (L:ℤ)) (s := ((Ls Y).filter (fun L : ℕ => h ∣ L)).filter
      (fun L : ℕ => (L:ℤ) ∈ S)) (t := S) (fun L hL => (mem_filter.mp hL).2)
      (fun a _ b _ hab => by simp only at hab; exact_mod_cast hab)
    exact_mod_cast c
  have hh : (0:ℝ) < h := by exact_mod_cast h1
  calc _ ≤ ∑ L ∈ (Ls Y).filter (fun L : ℕ => h ∣ L),
        (2 * log Y)^2 * (if (L:ℤ) ∈ S then (1:ℝ) else 0) := sum_le_sum bound
    _ = (2 * log Y)^2 * ∑ L ∈ (Ls Y).filter (fun L : ℕ => h ∣ L),
        (if (L:ℤ) ∈ S then (1:ℝ) else 0) := (mul_sum ..).symm
    _ ≤ (2 * log Y)^2 * (A * Y / (h * log Y ^ 2) * Gz (Kof 2 a b) * Gz h ^ κ) :=
        mul_le_mul_of_nonneg_left (inj.trans key) (by positivity)
    _ ≤ (2 * log Y)^2 * (A * Y / (h * log Y ^ 2) * 9 * Gz h ^ κ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_trans zero_le_one (Gz_one_le _)) _)
        exact mul_le_mul_of_nonneg_left hK (by positivity)
    _ = 36 * A * (Y / h) * Gz h ^ κ := by field_simp; ring

/-- (eq:four-v) at modulus `h`, unweighted, any class. -/
theorem blockVm (h52 : YoungLemma52) : ∃ (A : ℝ) (κ : ℕ), 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ Yof X ^ (1/5:ℝ) → ∀ c : ℕ,
      ∑ v ∈ (Vs (Yof X)).filter (fun v : ℕ => v % h = c % h), lam (2*v-1) ≤
        A * (Yof X / h) * Gz h ^ κ := by
  obtain ⟨A, κ, hA, ev⟩ := h52 41 3 (by norm_num) (by norm_num) 0
  refine ⟨6 * A, κ, by positivity, ?_⟩
  filter_upwards [tendsto_Yof.eventually ev, tendsto_Yof.eventually (eventually_ge_atTop (exp 4))]
    with X ev big h h1 hY5 c
  set Y := Yof X
  have Y0 : 0 < Y := Yof_pos X
  have lY : 4 ≤ log Y := by simpa using log_le_log (exp_pos _) big
  have Y11 : (11:ℝ) ≤ Y := by
    have : (11:ℝ) ≤ exp 4 := by
      have := quadratic_le_exp_of_nonneg (x := (4:ℝ)) (by norm_num); linarith
    linarith
  set a : Fin 2 → ℤ := ![2, 1]
  set b : Fin 2 → ℤ := ![-1, 0]
  have ha : ∀ i, a i = 1 ∨ a i = 2 := by intro i; fin_cases i <;> simp [a]
  have hz : |((-1:ℤ):ℝ)| ≤ 41 * Y := by norm_num; linarith
  have key := ev 1 a b (Or.inl rfl) ha (fun h => absurd h (by norm_num)) h c (-1) h1 hY5 hz
  have hK : Gz (Kof 1 a b) = 3 := by simp [Kof, a]; exact Gz_two
  rw [hK] at key
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one] at key
  set S := (Icc (-⌊41*Y⌋) ⌊41*Y⌋).filter (fun x : ℤ => x ≡ (c:ℤ) [ZMOD (h:ℕ)] ∧ x ≠ -1 ∧
      ∀ i : Fin 2, (i : ℕ) < 1 → (a i * x + b i).natAbs.Prime ∧ 3 * Y ≤ a i * x + b i)
  have l11 : log (11*Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num) Y0.ne']
    have : log (11:ℝ) ≤ log Y := log_le_log (by norm_num) Y11
    linarith
  have bound : ∀ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h),
      lam (2*v-1) ≤ (2 * log Y) * (if (v:ℤ) ∈ S then 1 else 0) := by
    intro v hv
    obtain ⟨hVs, hvc⟩ := mem_filter.mp hv
    obtain ⟨hr, v1, v2, -⟩ := mem_filter.mp hVs
    by_cases hp : lam (2*v-1) ≠ 0
    · have p1 := prime_of_lam_ne hp
      have v1' : 1 ≤ v := by
        have : (1:ℝ) ≤ v := by linarith
        exact_mod_cast this
      have mem : (v:ℤ) ∈ S := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, by omega, fun i hi => ?_⟩
        · have : (0:ℤ) ≤ ⌊41*Y⌋ := Int.floor_nonneg.mpr (by positivity)
          omega
        · exact Int.le_floor.mpr (by push_cast; linarith)
        · show (v:ℤ) % h = (c:ℤ) % h
          rw [← Int.natCast_mod, ← Int.natCast_mod, hvc]
        · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          subst hi0
          simp only [a, b, Matrix.cons_val_zero]
          refine ⟨?_, ?_⟩
          · have : (2 * (v:ℤ) + -1).natAbs = 2*v-1 := by omega
            rw [this]; exact p1
          · push_cast; linarith
      rw [if_pos mem, mul_one]
      refine (lam_le (by linarith) (M := 11*Y) ?_).trans l11
      have : ((2*v-1:ℕ):ℝ) ≤ 2*v := by exact_mod_cast (show 2*v-1 ≤ 2*v by omega)
      linarith
    · push_neg at hp
      rw [hp]
      exact mul_nonneg (by positivity) (by split <;> norm_num)
  have inj : ∑ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h), (if (v:ℤ) ∈ S then (1:ℝ) else 0) ≤
      S.card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have cc := card_le_card_of_injOn (fun v : ℕ => (v:ℤ)) (s := ((Vs Y).filter
      (fun v : ℕ => v % h = c % h)).filter (fun v : ℕ => (v:ℤ) ∈ S)) (t := S)
      (fun v hv => (mem_filter.mp hv).2) (fun a _ b _ hab => by simp only at hab; exact_mod_cast hab)
    exact_mod_cast cc
  have hh : (0:ℝ) < h := by exact_mod_cast h1
  calc _ ≤ ∑ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h),
        (2 * log Y) * (if (v:ℤ) ∈ S then (1:ℝ) else 0) := sum_le_sum bound
    _ = (2 * log Y) * ∑ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h),
        (if (v:ℤ) ∈ S then (1:ℝ) else 0) := (mul_sum ..).symm
    _ ≤ (2 * log Y) * (A * Y / (h * log Y ^ 1) * 3 * Gz h ^ κ) :=
        mul_le_mul_of_nonneg_left (inj.trans key) (by positivity)
    _ = 6 * A * (Y / h) * Gz h ^ κ := by field_simp; ring

end Young.Review
