/- Source: claude-young-review, Review/Lemma1/Count.lean. -/
import WithBV.Review.Lemma1.Tel

/-!
# Sums of periodic functions over a region (main term, first step)

For `F` periodic modulo `Q` in each coordinate and a region indicator `R`
supported well inside the box, `sum_x R(x) F(x)` is
`(sum_x R(x)) * avg_{[0,Q)^7} F` up to `sup|F| * max_t sum_y |R(y) - R(y - t)|`.
Averaging over the shifts `t in [0, Q)^7` gives the average of `F` at
every point; each shift moves the sum by the symmetric difference of `R`
and its translate.
-/

open Finset Real

namespace Review.Lemma1

/-- `[0, Q)^7` in `Z^7`. -/
noncomputable def perBox (Q : ℕ) : Finset (Fin 7 → ℤ) := Fintype.piFinset fun _ => Ico 0 (Q : ℤ)

/-- The period average. -/
noncomputable def avgQ (Q : ℕ) (F : (Fin 7 → ℤ) → ℂ) : ℂ :=
  ((Q : ℂ) ^ 7)⁻¹ * ∑ t ∈ perBox Q, F t

theorem perBox_card (Q : ℕ) : (perBox Q).card = Q ^ 7 := by
  unfold perBox; rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Ico]
  simp

/-- The average over the shifted period is the period average. -/
theorem sum_shift_period (Q : ℕ) (hQ : 1 ≤ Q) (F : (Fin 7 → ℤ) → ℂ)
    (hF : ∀ x, F x = F (fun k => x k % Q)) (x : Fin 7 → ℤ) :
    ∑ t ∈ perBox Q, F (x + t) = ∑ t ∈ perBox Q, F t := by
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  refine sum_nbij' (fun t k => (x k + t k) % Q) (fun s k => (s k - x k) % Q) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp only [perBox, Fintype.mem_piFinset, mem_Ico]
    intro k; exact ⟨Int.emod_nonneg _ hQ'.ne', Int.emod_lt_of_pos _ hQ'⟩
  · intro s _
    simp only [perBox, Fintype.mem_piFinset, mem_Ico]
    intro k; exact ⟨Int.emod_nonneg _ hQ'.ne', Int.emod_lt_of_pos _ hQ'⟩
  · intro t ht
    simp only [perBox, Fintype.mem_piFinset, mem_Ico] at ht
    funext k
    have := ht k
    rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod, add_sub_cancel_left,
      Int.emod_eq_of_lt this.1 this.2]
  · intro s hs
    simp only [perBox, Fintype.mem_piFinset, mem_Ico] at hs
    funext k
    have := hs k
    rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod, add_sub_cancel,
      Int.emod_eq_of_lt this.1 this.2]
  · intro t _
    rw [hF (x + t)]
    rfl

theorem perBox_mem {Q : ℕ} {t : Fin 7 → ℤ} (ht : t ∈ perBox Q) (k : Fin 7) : 0 ≤ t k ∧ t k < Q := by
  simp only [perBox, Fintype.mem_piFinset, mem_Ico] at ht; exact ht k

/-- Translating a region sum by `t in [0, Q)^7`. -/
theorem sum_translate (N Q : ℕ) (hQN : Q ≤ N) (R F : (Fin 7 → ℤ) → ℂ)
    (hR : ∀ x, R x ≠ 0 → x ∈ boxZ 7 (N - Q)) (t : Fin 7 → ℤ) (ht : t ∈ perBox Q) :
    ∑ x ∈ boxZ 7 N, R x * F (x + t) = ∑ y ∈ boxZ 7 N, R (y - t) * F y := by
  have inner : ∀ x ∈ boxZ 7 (N - Q), x ∈ boxZ 7 N := by
    intro x hx
    simp only [boxZ, Fintype.mem_piFinset, mem_Icc] at hx ⊢
    intro k; have := hx k; push_cast [Nat.cast_sub hQN] at this; constructor <;> linarith
  rw [← sum_subset (fun x hx => inner x hx) (fun x _ hx => by
    have : R x = 0 := by by_contra h; exact hx (hR x h)
    rw [this, zero_mul])]
  symm
  refine sum_bij_ne_zero (fun y _ _ => y - t) ?_ ?_ ?_ ?_
  · intro y _ hy
    exact hR _ (left_ne_zero_of_mul hy)
  · intro y _ _ y' _ _ e
    simpa using e
  · intro x hx hne
    refine ⟨x + t, ?_, ?_, by simp⟩
    · simp only [boxZ, Fintype.mem_piFinset, mem_Icc] at hx ⊢
      intro k; have a := hx k; have b := perBox_mem ht k
      push_cast [Nat.cast_sub hQN] at a; simp only [Pi.add_apply]; constructor <;> linarith
    · simpa using hne
  · intro y _ _
    simp

/-- The region sum of a periodic function is the region count times the period average,
up to `sup|F|` times the symmetric differences of the region and its translates. -/
theorem region_sum (N Q : ℕ) (hQ : 1 ≤ Q) (hQN : Q ≤ N) (R F : (Fin 7 → ℤ) → ℂ)
    (hF : ∀ x, F x = F (fun k => x k % Q)) (hR : ∀ x, R x ≠ 0 → x ∈ boxZ 7 (N - Q))
    (B D : ℝ) (hFB : ∀ x, ‖F x‖ ≤ B)
    (hD : ∀ t ∈ perBox Q, ∑ y ∈ boxZ 7 N, ‖R y - R (y - t)‖ ≤ D) :
    ‖∑ x ∈ boxZ 7 N, R x * F x - (∑ x ∈ boxZ 7 N, R x) * avgQ Q F‖ ≤ B * D := by
  have hQ0 : (Q : ℂ) ^ 7 ≠ 0 := by
    have : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    exact pow_ne_zero _ this
  have B0 : 0 ≤ B := le_trans (norm_nonneg _) (hFB 0)
  -- the count times the average, as an average over shifts
  have e1 : (∑ x ∈ boxZ 7 N, R x) * avgQ Q F =
      ((Q : ℂ) ^ 7)⁻¹ * ∑ t ∈ perBox Q, ∑ x ∈ boxZ 7 N, R x * F (x + t) := by
    unfold avgQ
    rw [sum_comm]
    simp only [← mul_sum, sum_shift_period Q hQ F hF]
    rw [← sum_mul]
    ring
  have e0 : ∑ x ∈ boxZ 7 N, R x * F x =
      ((Q : ℂ) ^ 7)⁻¹ * ∑ _t ∈ perBox Q, ∑ x ∈ boxZ 7 N, R x * F x := by
    rw [sum_const, perBox_card, nsmul_eq_mul]; push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hQ0, one_mul]
  rw [e1, e0, ← mul_sub, ← sum_sub_distrib]
  have each : ∀ t ∈ perBox Q, ‖∑ x ∈ boxZ 7 N, R x * F x - ∑ x ∈ boxZ 7 N, R x * F (x + t)‖ ≤
      B * D := by
    intro t ht
    rw [sum_translate N Q hQN R F hR t ht, ← sum_sub_distrib]
    calc ‖∑ x ∈ boxZ 7 N, (R x * F x - R (x - t) * F x)‖
        ≤ ∑ x ∈ boxZ 7 N, ‖R x - R (x - t)‖ * B := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
          rw [← sub_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hFB x) (norm_nonneg _)
      _ ≤ B * D := by rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hD t ht) B0
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((Q : ℝ) ^ 7)⁻¹ * ‖∑ t ∈ perBox Q, (∑ x ∈ boxZ 7 N, R x * F x -
        ∑ x ∈ boxZ 7 N, R x * F (x + t))‖
      ≤ ((Q : ℝ) ^ 7)⁻¹ * ∑ _t ∈ perBox Q, B * D :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum each)) (by positivity)
    _ = B * D := by
        rw [sum_const, perBox_card, nsmul_eq_mul]; push_cast
        have : (Q : ℝ) ^ 7 ≠ 0 := by
          have : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
          exact pow_ne_zero _ this
        field_simp

theorem card_boxZ6 (N : ℕ) : (boxZ 6 N).card = (2 * N + 1) ^ 6 := by
  unfold boxZ
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1; omega

/-- A linear form with a nonzero coefficient takes each value at most `(2N+1)^6`
times on the box. -/
theorem fiber_card (N : ℕ) (c : Fin 7 → ℤ) (k : Fin 7) (hk : c k ≠ 0) (n : ℤ) :
    ((boxZ 7 N).filter (fun y => ∑ l, c l * y l = n)).card ≤ (2 * N + 1) ^ 6 := by
  rw [← card_boxZ6 N]
  refine card_le_card_of_injOn (fun y => Fin.removeNth k y) ?_ ?_
  · intro y hy
    have hy := (mem_filter.mp hy).1
    simp only [boxZ, Fintype.mem_piFinset] at hy
    show Fin.removeNth k y ∈ boxZ 6 N
    unfold boxZ
    rw [Fintype.mem_piFinset]
    intro i; exact hy _
  · intro y hy y' hy' e
    have hy1 := (mem_filter.mp hy).2
    have hy2 := (mem_filter.mp hy').2
    have off : ∀ i, i ≠ k → y i = y' i := by
      intro i hi
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun e i'
    have hkk : y k = y' k := by
      have h1 : ∑ l, c l * y l = c k * y k + ∑ l ∈ univ.erase k, c l * y l := by
        rw [add_sum_erase univ (fun l => c l * y l) (mem_univ k)]
      have h2 : ∑ l, c l * y' l = c k * y' k + ∑ l ∈ univ.erase k, c l * y' l := by
        rw [add_sum_erase univ (fun l => c l * y' l) (mem_univ k)]
      have h3 : ∑ l ∈ univ.erase k, c l * y l = ∑ l ∈ univ.erase k, c l * y' l :=
        sum_congr rfl fun l hl => by rw [off l (ne_of_mem_erase hl)]
      have : c k * y k = c k * y' k := by linarith
      exact mul_left_cancel₀ hk this
    funext i
    by_cases hi : i = k
    · subst hi; exact hkk
    · exact off i hi

/-- `sum_{y in box} g(l(y)) <= (2N+1)^6 sum_{n in T} g(n)` for `g >= 0` supported in `T`. -/
theorem sum_form_le (N : ℕ) (c : Fin 7 → ℤ) (k : Fin 7) (hk : c k ≠ 0) (g : ℤ → ℝ)
    (hg : ∀ n, 0 ≤ g n) (T : Finset ℤ) (hT : ∀ n, g n ≠ 0 → n ∈ T) :
    ∑ y ∈ boxZ 7 N, g (∑ l, c l * y l) ≤ (2 * N + 1) ^ 6 * ∑ n ∈ T, g n := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := boxZ 7 N) (t := (boxZ 7 N).image fun y => ∑ l, c l * y l)
    (g := fun y => ∑ l, c l * y l) (fun y hy => mem_image_of_mem _ hy)]
  have each : ∀ n, ∑ y ∈ (boxZ 7 N).filter (fun y => ∑ l, c l * y l = n), g (∑ l, c l * y l) ≤
      (2 * N + 1) ^ 6 * g n := by
    intro n
    rw [sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2], sum_const, nsmul_eq_mul]
    have := fiber_card N c k hk n
    have : (((boxZ 7 N).filter (fun y => ∑ l, c l * y l = n)).card : ℝ) ≤ (2 * N + 1) ^ 6 := by
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (hg n)
  calc ∑ n ∈ (boxZ 7 N).image (fun y => ∑ l, c l * y l),
        ∑ y ∈ (boxZ 7 N).filter (fun y => ∑ l, c l * y l = n), g (∑ l, c l * y l)
      ≤ ∑ n ∈ (boxZ 7 N).image (fun y => ∑ l, c l * y l), (2 * N + 1) ^ 6 * g n :=
        sum_le_sum fun n _ => each n
    _ = (2 * N + 1) ^ 6 * ∑ n ∈ (boxZ 7 N).image (fun y => ∑ l, c l * y l), g n := by
        rw [mul_sum]
    _ ≤ (2 * N + 1) ^ 6 * ∑ n ∈ T, g n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← sum_filter_ne_zero]
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn; exact hT n (mem_filter.mp hn).2
        · intro n _ _; exact hg n

/-- Integers within `S` of a real `a`: at most `2S + 1`. -/
theorem card_near (a : ℝ) (S : ℕ) (T : Finset ℤ) :
    ∑ n ∈ T, (if |(n : ℝ) - a| ≤ S then (1 : ℝ) else 0) ≤ 2 * S + 1 := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have sub : T.filter (fun n : ℤ => |(n : ℝ) - a| ≤ S) ⊆ Icc ⌈a - S⌉ ⌊a + S⌋ := by
    intro n hn
    have h := abs_le.mp (mem_filter.mp hn).2
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have c1 := card_le_card sub
  rw [Int.card_Icc] at c1
  have f1 := Int.floor_le (a + S)
  have f2 := Int.le_ceil (a - S)
  have : ((⌊a + S⌋ + 1 - ⌈a - S⌉).toNat : ℝ) ≤ 2 * S + 1 := by
    have h3 : (⌊a + S⌋ : ℝ) - ⌈a - S⌉ ≤ 2 * S := by linarith
    have h4 : ⌊a + S⌋ - ⌈a - S⌉ ≤ 2 * (S : ℤ) := by exact_mod_cast h3
    have : (⌊a + S⌋ + 1 - ⌈a - S⌉).toNat ≤ 2 * S + 1 := by omega
    exact_mod_cast this
  calc ((T.filter (fun n : ℤ => |(n : ℝ) - a| ≤ S)).card : ℝ) ≤ ((⌊a + S⌋ + 1 - ⌈a - S⌉).toNat : ℝ) := by
        exact_mod_cast c1
    _ ≤ 2 * S + 1 := this

/-- The region of `T_sigma`: `h != 0` and every form in its interval. -/
noncomputable def Rg (Y : ℝ) (x : Fin 7 → ℤ) : ℂ :=
  hne (x 2) * ∏ j, indI (Review.Lemma1.jlo Y j) (jhi Y j) (psiZ Review.Almost.Mf x j)

theorem Mf_row_ne (j : Fin 18) : ∃ k, Review.Almost.Mf j k ≠ 0 := by
  obtain ⟨k, hk⟩ := Review.Almost.Mf_row j
  refine ⟨k, fun h => ?_⟩
  rw [h] at hk
  revert hk; decide

theorem indI_jump (a b : ℝ) (n s : ℤ) :
    ‖indI a b n - indI a b (n - s)‖ ≤
      (if |(n : ℝ) - a| ≤ |(s : ℝ)| then 1 else 0) + (if |(n : ℝ) - b| ≤ |(s : ℝ)| then 1 else 0) := by
  have R0 : 0 ≤ (if |(n : ℝ) - a| ≤ |(s : ℝ)| then (1 : ℝ) else 0) +
      (if |(n : ℝ) - b| ≤ |(s : ℝ)| then 1 else 0) := by
    split_ifs <;> norm_num
  have R1 : (|(n : ℝ) - a| ≤ |(s : ℝ)| ∨ |(n : ℝ) - b| ≤ |(s : ℝ)|) →
      1 ≤ (if |(n : ℝ) - a| ≤ |(s : ℝ)| then (1 : ℝ) else 0) +
        (if |(n : ℝ) - b| ≤ |(s : ℝ)| then 1 else 0) := by
    rintro (h | h) <;> split_ifs <;> first | norm_num | tauto
  have ns : (((n - s : ℤ)) : ℝ) = n - s := by push_cast; ring
  have sa := le_abs_self (s : ℝ)
  have sb := neg_abs_le (s : ℝ)
  unfold indI
  rw [ns]
  by_cases hp : a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b <;> by_cases hq : a ≤ (n : ℝ) - s ∧ (n : ℝ) - s ≤ b
  · rw [if_pos hp, if_pos hq]; simpa using R0
  · rw [if_pos hp, if_neg hq]
    simp only [sub_zero, norm_one]
    apply R1
    rw [not_and_or, not_le, not_le] at hq
    rcases hq with hq | hq
    · left; rw [abs_le]; constructor <;> linarith [hp.1]
    · right; rw [abs_le]; constructor <;> linarith [hp.2]
  · rw [if_neg hp, if_pos hq]
    simp only [zero_sub, norm_neg, norm_one]
    apply R1
    rw [not_and_or, not_le, not_le] at hp
    rcases hp with hp | hp
    · left; rw [abs_le]; constructor <;> linarith [hq.1]
    · right; rw [abs_le]; constructor <;> linarith [hq.2]
  · rw [if_neg hp, if_neg hq]; simpa using R0

theorem norm_hne_le (h : ℤ) : ‖hne h‖ ≤ 1 := by unfold hne; split_ifs <;> simp
theorem norm_indI_le (a b : ℝ) (n : ℤ) : ‖indI a b n‖ ≤ 1 := by unfold indI; split_ifs <;> simp

theorem psiZ_sub (x t : Fin 7 → ℤ) (j : Fin 18) :
    psiZ Review.Almost.Mf (x - t) j =
      psiZ Review.Almost.Mf x j - ∑ l, Review.Almost.Mf j l * t l := by
  unfold psiZ; simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]; ring

theorem abs_shift_le {Q : ℕ} {t : Fin 7 → ℤ} (ht : t ∈ perBox Q) (j : Fin 18) :
    |((∑ l, Review.Almost.Mf j l * t l : ℤ) : ℝ)| ≤ 10 * Q := by
  have h := abs_sum_mul_le (Review.Almost.Mf j) t Q (fun l => by
    have := perBox_mem ht l; rw [abs_le]; constructor <;> omega)
  have hm := Mf_abs j
  have : |∑ l, Review.Almost.Mf j l * t l| ≤ 10 * (Q : ℤ) := by
    calc |∑ l, Review.Almost.Mf j l * t l| ≤ (∑ l, |Review.Almost.Mf j l|) * Q := h
      _ ≤ 10 * Q := mul_le_mul_of_nonneg_right hm (by positivity)
  rw [← Int.cast_abs]; exact_mod_cast this

/-- The region moves little under a shift in `[0, Q)^7`. -/
theorem Rg_shift (N Q : ℕ) (Y : ℝ) (t : Fin 7 → ℤ) (ht : t ∈ perBox Q) :
    ∑ y ∈ boxZ 7 N, ‖Rg Y y - Rg Y (y - t)‖ ≤
      (2 * N + 1) ^ 6 * (4 + 18 * (2 * (2 * (10 * Q) + 1))) := by
  classical
  set S : ℕ := 10 * Q
  -- pointwise bound
  have pt : ∀ y, ‖Rg Y y - Rg Y (y - t)‖ ≤ ‖hne (y 2) - hne ((y - t) 2)‖ +
      ∑ j, ((if |(psiZ Review.Almost.Mf y j : ℝ) - jlo Y j| ≤ S then 1 else 0) +
        (if |(psiZ Review.Almost.Mf y j : ℝ) - jhi Y j| ≤ S then 1 else 0)) := by
    intro y
    unfold Rg
    set a := hne (y 2); set b := hne ((y - t) 2)
    set A := ∏ j, indI (jlo Y j) (jhi Y j) (psiZ Review.Almost.Mf y j)
    set B' := ∏ j, indI (jlo Y j) (jhi Y j) (psiZ Review.Almost.Mf (y - t) j)
    have hA : ‖A‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_indI_le _ _ _
    have hb : ‖b‖ ≤ 1 := norm_hne_le _
    have e : a * A - b * B' = (a - b) * A + b * (A - B') := by ring
    have hAB : ‖A - B'‖ ≤ ∑ j, ((if |(psiZ Review.Almost.Mf y j : ℝ) - jlo Y j| ≤ S then 1 else 0) +
        (if |(psiZ Review.Almost.Mf y j : ℝ) - jhi Y j| ≤ S then 1 else 0)) := by
      have := norm_prod_sub_prod univ (fun j => indI (jlo Y j) (jhi Y j) (psiZ Review.Almost.Mf y j))
        (fun j => indI (jlo Y j) (jhi Y j) (psiZ Review.Almost.Mf (y - t) j)) 1 le_rfl
        (fun j => norm_indI_le _ _ _) (fun j => norm_indI_le _ _ _)
      rw [one_pow, one_mul] at this
      refine this.trans (sum_le_sum fun j _ => ?_)
      rw [psiZ_sub]
      refine (indI_jump _ _ _ _).trans ?_
      have hs := abs_shift_le ht j
      have hS : (10 * (Q : ℝ)) = (S : ℝ) := by simp [S]
      rw [hS] at hs
      apply add_le_add <;> split_ifs <;> first | (exfalso; linarith) | norm_num
    calc ‖a * A - b * B'‖ = ‖(a - b) * A + b * (A - B')‖ := by rw [e]
      _ ≤ ‖a - b‖ * 1 + 1 * ‖A - B'‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
          · exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ ≤ _ := by rw [mul_one, one_mul]; exact add_le_add le_rfl hAB
  -- the h-part
  have hpart : ∑ y ∈ boxZ 7 N, ‖hne (y 2) - hne ((y - t) 2)‖ ≤ (2 * N + 1) ^ 6 * 4 := by
    have := sum_form_le N (Pi.single 2 1) 2 (by simp)
      (fun m => ‖hne m - hne (m - t 2)‖) (fun _ => norm_nonneg _) {0, t 2} (by
        intro m hm
        by_contra hmT
        simp only [mem_insert, mem_singleton, not_or] at hmT
        apply hm
        unfold hne
        rw [if_pos hmT.1, if_pos (sub_ne_zero.mpr hmT.2)]; simp)
    have e : ∀ y : Fin 7 → ℤ, ∑ l, (Pi.single (2 : Fin 7) (1 : ℤ) : Fin 7 → ℤ) l * y l = y 2 := by
      intro y; simp [Pi.single_apply]
    simp only [e] at this
    refine (le_of_eq_of_le (sum_congr rfl fun y _ => by rw [Pi.sub_apply]) this).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have b2 : ∀ m : ℤ, ‖hne m - hne (m - t 2)‖ ≤ 2 := fun m =>
      (norm_sub_le _ _).trans (by linarith [norm_hne_le m, norm_hne_le (m - t 2)])
    calc ∑ n ∈ ({0, t 2} : Finset ℤ), ‖hne n - hne (n - t 2)‖ ≤ ∑ _n ∈ ({0, t 2} : Finset ℤ), (2 : ℝ) :=
          sum_le_sum fun n _ => b2 n
      _ ≤ 4 := by
          rw [sum_const, nsmul_eq_mul]
          have : (({0, t 2} : Finset ℤ).card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
          linarith
  -- each form part
  have fpart : ∀ (j : Fin 18) (a : ℝ), ∑ y ∈ boxZ 7 N,
      (if |(psiZ Review.Almost.Mf y j : ℝ) - a| ≤ S then (1 : ℝ) else 0) ≤
        (2 * N + 1) ^ 6 * (2 * S + 1) := by
    intro j a
    obtain ⟨k, hk⟩ := Mf_row_ne j
    have := sum_form_le N (Review.Almost.Mf j) k hk
      (fun m => if |(m : ℝ) - (a + 1)| ≤ S then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
      (Icc ⌈a + 1 - S⌉ ⌊a + 1 + S⌋) (by
        intro m hm
        have h : |(m : ℝ) - (a + 1)| ≤ S := by by_contra h; exact hm (if_neg h)
        have h' := abs_le.mp h
        exact mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩)
    have e : ∀ y : Fin 7 → ℤ, (if |(psiZ Review.Almost.Mf y j : ℝ) - a| ≤ S then (1 : ℝ) else 0) =
        (fun m : ℤ => if |(m : ℝ) - (a + 1)| ≤ S then (1 : ℝ) else 0)
          (∑ l, Review.Almost.Mf j l * y l) := by
      intro y
      simp only [psiZ]; push_cast
      rw [show (∑ l, (Review.Almost.Mf j l : ℝ) * y l - 1 - a) =
        (∑ l, (Review.Almost.Mf j l : ℝ) * y l - (a + 1)) by ring]
    rw [sum_congr rfl fun y _ => e y]
    refine this.trans (mul_le_mul_of_nonneg_left (card_near _ _ _) (by positivity))
  calc ∑ y ∈ boxZ 7 N, ‖Rg Y y - Rg Y (y - t)‖
      ≤ ∑ y ∈ boxZ 7 N, (‖hne (y 2) - hne ((y - t) 2)‖ +
        ∑ j, ((if |(psiZ Review.Almost.Mf y j : ℝ) - jlo Y j| ≤ S then 1 else 0) +
          (if |(psiZ Review.Almost.Mf y j : ℝ) - jhi Y j| ≤ S then 1 else 0))) :=
        sum_le_sum fun y _ => pt y
    _ = ∑ y ∈ boxZ 7 N, ‖hne (y 2) - hne ((y - t) 2)‖ +
        ∑ j, (∑ y ∈ boxZ 7 N, (if |(psiZ Review.Almost.Mf y j : ℝ) - jlo Y j| ≤ S then 1 else 0) +
          ∑ y ∈ boxZ 7 N, (if |(psiZ Review.Almost.Mf y j : ℝ) - jhi Y j| ≤ S then 1 else 0)) := by
        rw [sum_add_distrib, sum_comm]
        congr 1
        exact sum_congr rfl fun j _ => sum_add_distrib
    _ ≤ (2 * (N : ℝ) + 1) ^ 6 * 4 + ∑ _j : Fin 18,
        ((2 * (N : ℝ) + 1) ^ 6 * (2 * (S : ℝ) + 1) + (2 * (N : ℝ) + 1) ^ 6 * (2 * (S : ℝ) + 1)) :=
        add_le_add hpart (sum_le_sum fun j _ => add_le_add (fpart j _) (fpart j _))
    _ = (2 * N + 1) ^ 6 * (4 + 18 * (2 * (2 * (10 * Q) + 1))) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; simp only [S]; push_cast; ring

end Review.Lemma1
