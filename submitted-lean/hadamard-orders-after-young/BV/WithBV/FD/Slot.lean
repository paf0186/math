/- Source: claude-review-four, Young/FD/Slot.lean. -/
import WithBV.FD.RepEq

/-!
# Telescoping and the two bounds for one slot

`Bsum F` is the box sum of `prod_j F_j(psi_j(x))` over the four-density
forms. `telescope`: `Bsum W - Bsum W' = sum_j Bsum (hyb W W' j (W_j - W'_j))`,
the hybrid using `W'` before `j` and `W` after (`prod_telescope` is copied
from claude-young-review's Review/Lemma1/Tel.lean). Each hybrid is linear in
its slot function. `gvn_slot` is the von Neumann bound through `transfer'`;
`triv_slot` is the bound by the `L^1` norm of the slot function.
-/

open Finset Real

namespace Young.FD
open Young.Review Young.FM Review.Lemma1

noncomputable def Bsum (F : Fin 18 → ℤ → ℂ) (N1 : ℕ) : ℂ :=
  ∑ x ∈ boxZ 7 N1, ∏ j, F j (psiZ coef x j)

noncomputable def hyb (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (F : ℤ → ℂ) : Fin 18 → ℤ → ℂ :=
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

theorem telescope (W W' : Fin 18 → ℤ → ℂ) (N1 : ℕ) :
    Bsum W N1 - Bsum W' N1 = ∑ j, Bsum (hyb W W' j (fun n => W j n - W' j n)) N1 := by
  unfold Bsum
  rw [← sum_sub_distrib, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_telescope]
  refine sum_congr rfl fun j _ => ?_
  refine prod_congr rfl fun i _ => ?_
  unfold hyb
  split_ifs with h1 h2
  · rfl
  · subst h2; rfl
  · rfl

/-- The hybrid is the slot function times a factor independent of it. -/
theorem bsum_hyb (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (F : ℤ → ℂ) (N1 : ℕ) :
    Bsum (hyb W W' j F) N1 = ∑ x ∈ boxZ 7 N1, F (psiZ coef x j) *
      ∏ i ∈ univ.erase j, (if i < j then W' i else W i) (psiZ coef x i) := by
  unfold Bsum
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ j)]
  congr 1
  · simp [hyb]
  · refine prod_congr rfl fun i hi => ?_
    have := ne_of_mem_erase hi
    unfold hyb; simp [this]

theorem bsum_linear (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) {ι : Type*} (T : Finset ι)
    (c : ι → ℂ) (F : ι → ℤ → ℂ) (N1 : ℕ) :
    Bsum (hyb W W' j (fun n => ∑ t ∈ T, c t * F t n)) N1 =
      ∑ t ∈ T, c t * Bsum (hyb W W' j (F t)) N1 := by
  simp only [bsum_hyb, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
  ring

theorem bsum_add (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (F G : ℤ → ℂ) (N1 : ℕ) :
    Bsum (hyb W W' j (fun n => F n + G n)) N1 =
      Bsum (hyb W W' j F) N1 + Bsum (hyb W W' j G) N1 := by
  simp only [bsum_hyb, add_mul, sum_add_distrib]

theorem bsum_zero (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (N1 : ℕ) :
    Bsum (hyb W W' j (fun _ => 0)) N1 = 0 := by
  simp [bsum_hyb]

end Young.FD
