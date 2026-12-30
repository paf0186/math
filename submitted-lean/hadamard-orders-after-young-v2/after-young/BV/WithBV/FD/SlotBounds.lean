/- Source: claude-review-four, Young/FD/SlotBounds.lean. -/
import WithBV.FD.Slot

/-!
# The von Neumann bound and the trivial bound for one slot
-/

open Finset Real

namespace Young.FD
open Young.Review Young.FM Review.Lemma1

/-- The von Neumann bound for the hybrid with slot function `F` at `j`. -/
theorem gvn_slot {P N N1 : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (W W' : Fin 18 → ℤ → ℂ)
    (j : Fin 18) (F : ℤ → ℂ) (hF : ∀ u, F u ≠ 0 → 0 ≤ u ∧ u < N)
    (hW : ∀ i u, W i u ≠ 0 → 0 ≤ u ∧ u < N ∧ Odd u)
    (hW' : ∀ i u, W' i u ≠ 0 → 0 ≤ u ∧ u < N ∧ Odd u)
    (B : ℝ) (hB : 0 < B) (hWB : ∀ i u, ‖W i u‖ ≤ B) (hW'B : ∀ i u, ‖W' i u‖ ≤ B)
    (hN1 : 3 * N ≤ 2 * N1) (hP1 : 2 * N1 < P) (hPM : 6 * N1 + 1 + N ≤ P) (hPN : 18 * N ≤ P) :
    ‖Bsum (hyb W W' j F) N1‖ ^ (2 ^ 17) ≤
      ((P : ℝ) ^ 7 * B ^ 17) ^ (2 ^ 17) * ((P : ℝ) ^ 18)⁻¹ * (gZ 17 F).re := by
  have hj : hyb W W' j F j = F := by simp [hyb]
  have key := transfer' (d := 7) (m := 16) (P := P) (N := N) (N1 := N1) hP2 coef (Rfd j)
    (Rfd_inv j) (hyb W W' j F) j (Rfd_zero j)
    (fun i u hu => by
      unfold hyb at hu
      split_ifs at hu with h1 h2
      · exact ⟨(hW' i u hu).1, (hW' i u hu).2.1⟩
      · exact hF u hu
      · exact ⟨(hW i u hu).1, (hW i u hu).2.1⟩)
    (fun i u hi hu => by
      by_cases h1 : i < j
      · have e : hyb W W' j F i = W' i := by simp [hyb, h1]
        rw [e] at hu; exact (hW' i u hu).2.2
      · have e : hyb W W' j F i = W i := by simp [hyb, h1, hi]
        rw [e] at hu; exact (hW i u hu).2.2)
    (fun k => by
      have := Rfd_abs j k
      have h3 : (∑ i, |Rfd j k i|) * (N:ℤ) ≤ 3 * N := by
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have : (3 * N : ℤ) ≤ 2 * N1 := by exact_mod_cast hN1
      linarith)
    hP1
    (fun i => by
      have := coef_abs i
      have h6 : (∑ l, |coef i l|) * (N1:ℤ) ≤ 6 * N1 := mul_le_mul_of_nonneg_right this (by positivity)
      have : ((6 * N1 + 1 + N : ℕ) : ℤ) ≤ P := by exact_mod_cast hPM
      push_cast at this
      linarith)
    (by simpa using hPN)
    (fun i hi => by
      obtain ⟨k, l, hkl⟩ := coef_two j i (Ne.symm hi)
      refine ⟨k, l, ?_⟩
      have := good_ne_zero (p := P) hP2 hkl
      push_cast at this
      exact this)
    B hB
    (fun i hi u => by
      by_cases h1 : i < j
      · have e : hyb W W' j F i = W' i := by simp [hyb, h1]
        rw [e]; exact hW'B i u
      · have e : hyb W W' j F i = W i := by simp [hyb, h1, hi]
        rw [e]; exact hWB i u)
  rw [hj] at key
  exact key

/-- At most `(2 N1 + 1)^6` points of the box share a value of a form. -/
theorem fiber_card (j : Fin 18) (N1 : ℕ) (n : ℤ) :
    ((boxZ 7 N1).filter (fun x => psiZ coef x j = n)).card ≤ (2 * N1 + 1) ^ 6 := by
  classical
  set l : Fin 7 := if h : j.val < 2 then ⟨j.val, by omega⟩ else ⟨3 + (j.val - 2) / 4, by omega⟩
  have hl : coef j l ≠ 0 := by
    have : ∀ j : Fin 18, coef j (if h : j.val < 2 then ⟨j.val, by omega⟩ else
        ⟨3 + (j.val - 2) / 4, by omega⟩) ≠ 0 := by decide
    exact this j
  have inj : Set.InjOn (fun x : Fin 7 → ℤ => fun i : Fin 6 => x (l.succAbove i))
      ((boxZ 7 N1).filter (fun x => psiZ coef x j = n) : Set (Fin 7 → ℤ)) := by
    intro x hx y hy hxy
    simp only [coe_filter, Set.mem_setOf_eq] at hx hy
    have off : ∀ i, i ≠ l → x i = y i := by
      intro i hi
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      exact congrFun hxy i'
    have e : ∑ k, coef j k * x k = ∑ k, coef j k * y k := by
      have := hx.2; have := hy.2; unfold psiZ at *; linarith
    rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ _ (mem_univ l)] at e
    have rest : ∑ k ∈ univ.erase l, coef j k * x k = ∑ k ∈ univ.erase l, coef j k * y k :=
      sum_congr rfl fun k hk => by rw [off k (ne_of_mem_erase hk)]
    rw [rest] at e
    have : coef j l * x l = coef j l * y l := by linarith
    have hxl := mul_left_cancel₀ hl this
    funext i
    by_cases h : i = l
    · subst h; exact hxl
    · exact off i h
  have := card_le_card_of_injOn (t := boxZ 6 N1) _ (fun x hx => ?_) inj
  · refine this.trans (le_of_eq ?_)
    unfold boxZ
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1; omega
  · simp only [coe_filter, Set.mem_setOf_eq] at hx
    rw [mem_coe]
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx.1 (l.succAbove i)

/-- The trivial bound through the `L^1` norm of the slot function. -/
theorem triv_slot (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (F : ℤ → ℂ) (N N1 : ℕ)
    (hF : ∀ u, F u ≠ 0 → 0 ≤ u ∧ u < N)
    (B : ℝ) (hB : 0 ≤ B) (hWB : ∀ i u, ‖W i u‖ ≤ B) (hW'B : ∀ i u, ‖W' i u‖ ≤ B) :
    ‖Bsum (hyb W W' j F) N1‖ ≤
      B ^ 17 * (2 * N1 + 1) ^ 6 * ∑ n ∈ range N, ‖F n‖ := by
  classical
  rw [bsum_hyb]
  have each : ∀ x ∈ boxZ 7 N1, ‖F (psiZ coef x j) * ∏ i ∈ univ.erase j,
      (if i < j then W' i else W i) (psiZ coef x i)‖ ≤ ‖F (psiZ coef x j)‖ * B ^ 17 := by
    intro x _
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ i ∈ univ.erase j, ‖(if i < j then W' i else W i) (psiZ coef x i)‖
        ≤ ∏ i ∈ univ.erase j, B := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
          split_ifs
          · exact hW'B _ _
          · exact hWB _ _)
      _ = B ^ 17 := by rw [prod_const, card_erase_of_mem (mem_univ j)]; simp
  refine (norm_sum_le _ _).trans ((sum_le_sum each).trans ?_)
  rw [← sum_mul, mul_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- sum over values
  rw [sum_comp (fun n => ‖F n‖) (fun x => psiZ coef x j)]
  calc ∑ n ∈ (boxZ 7 N1).image (fun x => psiZ coef x j),
        ((boxZ 7 N1).filter (fun x => psiZ coef x j = n)).card • ‖F n‖
      ≤ ∑ n ∈ (boxZ 7 N1).image (fun x => psiZ coef x j), ((2 * N1 + 1) ^ 6 : ℝ) * ‖F n‖ := by
        refine sum_le_sum fun n _ => ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast fiber_card j N1 n
    _ = ((2 * N1 + 1) ^ 6 : ℝ) * ∑ n ∈ (boxZ 7 N1).image (fun x => psiZ coef x j), ‖F n‖ := by
        rw [mul_sum]
    _ ≤ ((2 * N1 + 1) ^ 6 : ℝ) * ∑ n ∈ range N, ‖F n‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : ∑ n ∈ (boxZ 7 N1).image (fun x => psiZ coef x j), ‖F n‖ ≤
            ∑ n ∈ ((range N).image (fun m : ℕ => (m : ℤ))), ‖F n‖ := by
          rw [← sum_filter_ne_zero]
          refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => norm_nonneg _)
          obtain ⟨-, hn⟩ := mem_filter.mp hn
          have := hF n (by intro h; apply hn; rw [h, norm_zero])
          exact mem_image.mpr ⟨n.toNat, mem_range.mpr (by omega), by omega⟩
        refine this.trans (le_of_eq ?_)
        rw [sum_image (fun a _ b _ h => by exact_mod_cast h)]

end Young.FD
