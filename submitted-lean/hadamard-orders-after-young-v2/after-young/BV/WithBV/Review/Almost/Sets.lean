/- Source: claude-young-review, Review/Almost/Sets.lean. -/
import WithBV.Review.Almost.Asymptotics
import WithBV.Review.Almost.Expand

/-!
# The admissible set as a product of `q`, `L` and `v` ranges

`adm X` splits as `q in qset X`, `L in Lset X`, `v in vset X L`, so
`F_w(n)` is the sum `Expand.G` of almost.tex Section 3.
-/

open Finset Real

namespace Review.Almost

def qc (X q : ℕ) : Prop := Q X / 10 ≤ q ∧ (q : ℝ) ≤ Q X / 3 ∧ (q + 3) % (2 * Δ X) = 0
def Lc (X L : ℕ) : Prop := 7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X ∧ Odd L
def vc (X L v : ℕ) : Prop := 2.5 * Y X ≤ v ∧ (v : ℝ) ≤ 2.6 * Y X ∧ v % Δ X = L % Δ X

open Classical in
noncomputable def qset (X : ℕ) : Finset ℕ := (range (2 * X + 1)).filter (qc X)
open Classical in
noncomputable def Lset (X : ℕ) : Finset ℕ := (range (2 * X + 1)).filter (Lc X)
open Classical in
noncomputable def vset (X L : ℕ) : Finset ℕ := (range (2 * X + 1)).filter (vc X L)

/-- `b(L) = lambda(2L - 1)`. -/
noncomputable def bL (L : ℕ) : ℝ := lam (2 * L - 1)

/-- `D_z = B - B_z`. -/
noncomputable def Dz (z L v : ℕ) : ℝ := B L v - Bz z L v

theorem Adm_iff (X q L v : ℕ) : Adm X q L v ↔ qc X q ∧ Lc X L ∧ vc X L v := by
  unfold Adm qc Lc vc; tauto

theorem F_eq (w : ℕ → ℕ → ℝ) (X n : ℕ) :
    F w X n = Expand.G (qset X) (Lset X) (vset X) lam bL w n := by
  classical
  unfold F Expand.G adm qset Lset vset
  rw [filter_filter, sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_product, sum_filter]
  by_cases hq : qc X q
  · simp only [hq, if_true]
    refine sum_congr rfl fun L _ => ?_
    rw [sum_filter]
    by_cases hL : Lc X L
    · simp only [hL, if_true]
      refine sum_congr rfl fun v _ => ?_
      rw [Adm_iff]
      by_cases hv : vc X L v
      · simp [hq, hL, hv, bL]
      · simp [hv]
    · simp only [hL, if_false]
      rw [sum_eq_zero]
      intro v _
      rw [Adm_iff]; simp [hL]
  · simp only [hq, if_false]
    rw [sum_eq_zero]
    intro x _
    rw [sum_eq_zero]
    intro v _
    rw [Adm_iff]; simp [hq]

theorem F_sub_eq (z X n : ℕ) :
    F B X n - F (Bz z) X n = Expand.G (qset X) (Lset X) (vset X) lam bL (Dz z) n := by
  classical
  rw [F_eq, F_eq]
  unfold Expand.G Dz
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun L _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

end Review.Almost
