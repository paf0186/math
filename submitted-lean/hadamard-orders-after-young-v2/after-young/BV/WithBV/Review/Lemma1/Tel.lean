/- Source: claude-young-review, Review/Lemma1/Tel.lean. -/
import WithBV.Review.Lemma1.SBound

/-!
# Telescoping the box sums

`Ssum W - Ssum W' = sum_j Ssum (hyb W W' j)`, where the hybrid uses `W'`
before slot `j`, `W_j - W'_j` at slot `j` and `W` after it. Each term is
linear in its slot function, and is bounded trivially by
`(2N+1)^7 B^17 sup |slot function|`.
-/

open Finset Real ComplexConjugate

namespace Review.Lemma1

open Review.Almost

/-- The hybrid weight family with slot function `F` at `j`. -/
noncomputable def hyb {k : Nat} (W W' : Fin k → ℤ → ℂ) (j : Fin k) (F : ℤ → ℂ) : Fin k → ℤ → ℂ :=
  fun i => if i < j then W' i else if i = j then F else W i

theorem prod_telescope {n : ℕ} (a b : Fin n → ℂ) :
    ∏ i, a i - ∏ i, b i = ∑ j, ∏ i, (if i < j then b i else if i = j then a i - b i else a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have e0 : ∏ i : Fin (n + 1), (if i < 0 then b i else if i = 0 then a i - b i else a i) =
        (a 0 - b 0) * ∏ i : Fin n, a i.succ := by
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero, Fin.not_lt_zero]
    have es : ∀ j : Fin n, ∏ i : Fin (n + 1),
        (if i < j.succ then b i else if i = j.succ then a i - b i else a i) =
        b 0 * ∏ i : Fin n, (if i < j then b i.succ else if i = j then a i.succ - b i.succ
          else a i.succ) := by
      intro j
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [e0, sum_congr rfl fun j _ => es j, ← mul_sum, ← ih (fun i => a i.succ) (fun i => b i.succ)]
    ring

private theorem telescope_at {k : Nat} (W W' : Fin k → ℤ → ℂ) (u : Fin k → ℤ) :
    (∏ i, W i (u i)) - (∏ i, W' i (u i)) =
      ∑ j, ∏ i, hyb W W' j (fun n => W j n - W' j n) i (u i) := by
  rw [prod_telescope]
  refine sum_congr rfl fun j _ => ?_
  refine prod_congr rfl fun i _ => ?_
  unfold hyb
  split_ifs with h1 h2
  · rfl
  · subst h2; rfl
  · rfl

theorem Ssum_telescope (Δ N : ℕ) (W W' : Fin 18 → ℤ → ℂ) :
    Ssum Δ N W - Ssum Δ N W' = ∑ j, Ssum Δ N (hyb W W' j (fun n => W j n - W' j n)) := by
  unfold Ssum
  rw [← sum_sub_distrib, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sub, telescope_at W W' (psiZ Mf x), mul_sum]

private theorem slot_add_at {k : Nat} (W W' : Fin k → ℤ → ℂ) (u : Fin k → ℤ)
    (j : Fin k) (F G : ℤ → ℂ) :
    (∏ i, hyb W W' j (fun n => F n + G n) i (u i)) =
      (∏ i, hyb W W' j F i (u i)) + (∏ i, hyb W W' j G i (u i)) := by
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
    ← mul_prod_erase univ (fun i => hyb W W' j G i (u i)) (mem_univ j)]
  have e : ∀ H : ℤ → ℂ, ∏ i ∈ univ.erase j, hyb W W' j H i (u i) =
      ∏ i ∈ univ.erase j, hyb W W' j F i (u i) := by
    intro H
    refine prod_congr rfl fun i hi => ?_
    have := ne_of_mem_erase hi
    unfold hyb; simp [this]
  rw [e (fun n => F n + G n), e G]
  simp only [hyb, lt_irrefl, if_false, if_true]
  ring

theorem Ssum_slot_add (Δ N : ℕ) (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (F G : ℤ → ℂ) :
    Ssum Δ N (hyb W W' j (fun n => F n + G n)) =
      Ssum Δ N (hyb W W' j F) + Ssum Δ N (hyb W W' j G) := by
  unfold Ssum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [slot_add_at W W' (psiZ Mf x) j F G, mul_add]

theorem card_boxZ (N : ℕ) : (boxZ 7 N).card = (2 * N + 1) ^ 7 := by
  unfold boxZ
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1; omega

/-- The trivial bound for a hybrid term. -/
theorem Ssum_triv (Δ N : ℕ) (H : Fin 18 → ℤ → ℂ) (j : Fin 18) (B s : ℝ) (hB : 0 ≤ B)
    (hH : ∀ i ≠ j, ∀ n, ‖H i n‖ ≤ B) (hs : ∀ n, ‖H j n‖ ≤ s) :
    ‖Ssum Δ N H‖ ≤ (2 * N + 1) ^ 7 * (B ^ 17 * s) := by
  unfold Ssum
  have s0 : 0 ≤ s := le_trans (norm_nonneg _) (hs 0)
  refine (norm_sum_le _ _).trans ?_
  have : ∀ x ∈ boxZ 7 N, ‖cong Δ x * hne (x 2) * ∏ i, H i (psiZ Mf x i)‖ ≤ B ^ 17 * s := by
    intro x _
    rw [norm_mul, norm_mul]
    have c1 := norm_cong_le Δ x
    have h1 : ‖hne (x 2)‖ ≤ 1 := by unfold hne; split_ifs <;> simp
    have p1 : ‖∏ i, H i (psiZ Mf x i)‖ ≤ B ^ 17 * s := by
      rw [norm_prod, ← mul_prod_erase univ _ (mem_univ j)]
      have : ∏ i ∈ univ.erase j, ‖H i (psiZ Mf x i)‖ ≤ B ^ 17 := by
        calc ∏ i ∈ univ.erase j, ‖H i (psiZ Mf x i)‖ ≤ ∏ _i ∈ univ.erase j, B :=
              prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => hH i (ne_of_mem_erase hi) _
          _ = B ^ 17 := by rw [prod_const, card_erase_of_mem (mem_univ _)]; simp
      calc ‖H j (psiZ Mf x j)‖ * ∏ i ∈ univ.erase j, ‖H i (psiZ Mf x i)‖ ≤ s * B ^ 17 :=
            mul_le_mul (hs _) this (prod_nonneg fun _ _ => norm_nonneg _) s0
        _ = B ^ 17 * s := by ring
    calc ‖cong Δ x‖ * ‖hne (x 2)‖ * ‖∏ i, H i (psiZ Mf x i)‖ ≤ 1 * 1 * (B ^ 17 * s) := by
          apply mul_le_mul (mul_le_mul c1 h1 (norm_nonneg _) zero_le_one) p1 (norm_nonneg _)
            (by norm_num)
      _ = B ^ 17 * s := by ring
  calc ∑ x ∈ boxZ 7 N, ‖cong Δ x * hne (x 2) * ∏ i, H i (psiZ Mf x i)‖
      ≤ ∑ _x ∈ boxZ 7 N, B ^ 17 * s := sum_le_sum this
    _ = (2 * N + 1) ^ 7 * (B ^ 17 * s) := by rw [sum_const, card_boxZ, nsmul_eq_mul]; push_cast; ring

end Review.Lemma1
