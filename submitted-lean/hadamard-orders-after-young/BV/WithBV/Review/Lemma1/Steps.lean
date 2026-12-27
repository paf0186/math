/- Source: claude-young-review, Review/Lemma1/Steps.lean. -/
import WithBV.Review.Lemma1.Slots

/-!
# One telescoping slot

`slot_bound`: a box sum whose slot `j` carries `T` and whose other slots are
bounded by `B` is at most
`P^7 B^17 (c^(2^17) + 2^17 B'^(2^17) S0 / P)^(1/2^17) + (2N+1)^6 B^18`
when Teravainen's norm of the comparison function `D` on `(X0, X0+H0]` is at
most `c` and `sum_{n < P} |T 1_odd - D 1_(X0,X0+H0]|(n) <= S0`.
-/

open Finset Real

namespace Review.Lemma1

open Review.Almost

/-- Odd part of a weight family. -/
noncomputable def oddW (W : Fin 18 → ℤ → ℂ) : Fin 18 → ℤ → ℂ :=
  fun j n => if Odd n then W j n else 0

theorem Ssum_odd (Δ N : ℕ) (W : Fin 18 → ℤ → ℂ) : Ssum Δ N W = Ssum Δ N (oddW W) := by
  unfold Ssum oddW
  refine sum_congr rfl fun x _ => ?_
  congr 1
  exact prod_congr rfl fun j _ => by rw [if_pos (psiZ_odd x j)]

theorem ind_eq_indI (a b : ℝ) (n : ℤ) : ind ((⌈a⌉ : ℝ) - 1) (b - ((⌈a⌉ : ℝ) - 1)) n = indI a b n := by
  unfold ind indI
  congr 1
  apply propext
  rw [show (⌈a⌉ : ℝ) - 1 + (b - ((⌈a⌉ : ℝ) - 1)) = b by ring]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : ⌈a⌉ - 1 < n := by exact_mod_cast h1
    have : ⌈a⌉ ≤ n := by omega
    exact Int.ceil_le.mp this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : ⌈a⌉ ≤ n := Int.ceil_le.mpr h1
    have : ⌈a⌉ - 1 < n := by omega
    exact_mod_cast this

theorem ravg_lift_le {P : ℕ} [NeZero P] (f : ℤ → ℂ) :
    (ravg fun u : ZMod P => ‖lift P f u‖) = (P : ℝ)⁻¹ * ∑ n ∈ range P, ‖f n‖ := by
  unfold ravg lift
  rw [ZMod.card]
  congr 1
  refine sum_nbij' (fun u => u.val) (fun n => (n : ZMod P)) ?_ ?_ ?_ ?_ ?_
  · intro u _; exact mem_range.mpr (ZMod.val_lt u)
  · intro n _; exact mem_univ _
  · intro u _; exact ZMod.natCast_zmod_val u
  · intro n hn; exact ZMod.val_cast_of_lt (mem_range.mp hn)
  · intro u _; rfl

/-- The bound for one slot. -/
theorem slot_bound {P N : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (hP : 20 * N < P) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (W : Fin 18 → ℤ → ℂ) (j : Fin 18)
    (hW : ∀ i u, W i u ≠ 0 → 0 ≤ u ∧ u < N)
    (B Bt : ℝ) (hB : 1 ≤ B) (hWB : ∀ i ≠ j, ∀ u, ‖W i u‖ ≤ B) (hBt : 1 ≤ Bt)
    (hWt : ∀ u, ‖W j u‖ ≤ Bt)
    (D : ℤ → ℂ) (X0 H0 c S0 B' : ℝ) (hc : 0 ≤ c) (hB' : 1 ≤ B')
    (hI : ∀ n : ℤ, X0 < n ∧ (n : ℝ) ≤ X0 + H0 → 0 ≤ n ∧ n < N)
    (hne : ∃ n : ℤ, X0 < n ∧ (n : ℝ) ≤ X0 + H0)
    (hT : normI 17 X0 H0 D ≤ c)
    (hDB : ∀ n, ‖D n * ind X0 H0 n‖ ≤ B')
    (hS0 : ∑ n ∈ range P, ‖(if Odd (n : ℤ) then W j n else 0) - D n * ind X0 H0 n‖ ≤ S0) :
    ‖Ssum Δ N W‖ ≤ (P : ℝ) ^ 7 * B ^ 17 *
        (c ^ (2 ^ 17) + 2 ^ 17 * (max Bt B') ^ (2 ^ 17) * (S0 / P)) ^ (1 / 2 ^ 17 : ℝ) +
      (2 * N + 1) ^ 6 * (B ^ 17 * Bt) := by
  haveI : NeZero P := ⟨(Fact.out : P.Prime).ne_zero⟩
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  rw [Ssum_odd]
  have bound := S_bound hP2 Δ hΔ (oddW W)
    (fun i u hu => by
      unfold oddW at hu; split_ifs at hu with ho
      · exact ⟨(hW i u hu).1, (hW i u hu).2, ho⟩
      · exact absurd rfl hu)
    j B Bt hB (fun i hi u => by unfold oddW; split_ifs <;> simp [hWB i hi u]; linarith)
    (fun u => by unfold oddW; split_ifs <;> simp [hWt u]; linarith) hP
  refine bound.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  have g0 : 0 ≤ (gS 17 (lift P (oddW W j))).re := by
    have := gS_nonneg 16 (lift P (oddW W j)); simpa using this
  apply Real.rpow_le_rpow g0 _ (by positivity)
  -- compare with Teravainen's function
  have t0 := tera_gS (P := P) (N := N) (k := 16) D X0 H0 c hc hI hne (by omega) (by omega) hT
  have t : (gS 17 (lift P (fun n => D n * ind X0 H0 n))).re ≤ c ^ (2 ^ 17) := by simpa using t0
  set Mx := max Bt B'
  have sub := gS_sub_le 17 (lift P (oddW W j)) (lift P (fun n => D n * ind X0 H0 n)) Mx
    (le_trans hBt (le_max_left _ _))
    (fun u => by unfold lift oddW; split_ifs
                 · exact le_trans (hWt _) (le_max_left _ _)
                 · simp; linarith [le_max_left Bt B'])
    (fun u => by unfold lift; exact le_trans (hDB _) (le_max_right _ _))
  have avg_le : (ravg fun u : ZMod P => ‖lift P (oddW W j) u - lift P (fun n => D n * ind X0 H0 n) u‖)
      ≤ S0 / P := by
    have := ravg_lift_le (P := P) (fun n => (if Odd n then W j n else 0) - D n * ind X0 H0 n)
    simp only [lift, oddW] at this ⊢
    rw [this, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hS0 (by positivity)
  have re1 : (gS 17 (lift P (oddW W j))).re ≤
      (gS 17 (lift P (fun n => D n * ind X0 H0 n))).re + 2 ^ 17 * Mx ^ (2 ^ 17) * (S0 / P) := by
    have h1 := (Complex.re_le_norm _).trans sub
    have h2 : (gS 17 (lift P (oddW W j))).re - (gS 17 (lift P (fun n => D n * ind X0 H0 n))).re ≤
        ‖gS 17 (lift P (oddW W j)) - gS 17 (lift P (fun n => D n * ind X0 H0 n))‖ := by
      rw [← Complex.sub_re]; exact Complex.re_le_norm _
    have h3 : 2 ^ 17 * Mx ^ (2 ^ 17) * (ravg fun u : ZMod P =>
        ‖lift P (oddW W j) u - lift P (fun n => D n * ind X0 H0 n) u‖) ≤
        2 ^ 17 * Mx ^ (2 ^ 17) * (S0 / P) :=
      mul_le_mul_of_nonneg_left avg_le (by positivity)
    have := h2.trans (sub.trans h3)
    linarith
  exact re1.trans (add_le_add t le_rfl)

end Review.Lemma1
