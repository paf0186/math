/- Source: claude-young-review, Review/Almost/Fourth.lean. -/
import WithBV.Review.Almost.ReplaceOf

/-!
# The 18-form fourth moment (almost.tex Section 3)

`S(L, L', h)^4` expands over four pairs `(v_i, v_i')` with `v_i' - v_i = h`,
and each factor `D_z = B - B_z` over the choice `sigma` of prime weight
`B` or model weight `B_z` in each of the eight slots. With the weights
`b(L) b(L')` this is a signed sum of 256 sums `T_sigma` of products over
the eighteen fixed forms of `Forms.almostForms`.

Lemma 1 of almost.tex evaluates every `T_sigma` as a common main term
(local factors through `z` are the same for every `sigma`) times
`1 + O(1/z)` (the factors beyond `z`), up to `o(Y^7/Delta^6)`.
`Forms18` records exactly that consequence; `fourth_of` derives `Fourth`
from it by the cancellation `sum_sigma (-1)^|sigma| = 0`.
-/

open Finset Real Filter

namespace Review.Almost

/-- The weight in one slot: `B` (prime weights) or `B_z` (model). -/
noncomputable def W (z : ℕ) (model : Bool) (L v : ℕ) : ℝ := if model then Bz z L v else B L v

/-- The pairs `(v, v')` in range for `(L, L')`. -/
noncomputable def VV (X L L' : ℕ) : Finset (ℕ × ℕ) := vset X L ×ˢ vset X L'

open Classical in
/-- The inner sum over four pairs `(v_i, v_i')` with `v_i' - v_i = h`. -/
noncomputable def Inner (z X L L' : ℕ) (h : ℤ) (σ : Fin 4 × Fin 2 → Bool) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => VV X L L'),
    ∏ i : Fin 4, ((if ((x i).2 : ℤ) - (x i).1 = h then 1 else 0) *
      (W z (σ (i, 0)) L (x i).1 * W z (σ (i, 1)) L' (x i).2))

/-- The 18-form sum for the choice `sigma` of weights in the eight slots
`(i, 0) = (L, v_i)` and `(i, 1) = (L', v_i')`. -/
noncomputable def Tσ (z X : ℕ) (σ : Fin 4 × Fin 2 → Bool) : ℝ :=
  ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, bL L * bL L' * Jw X L L' h * Inner z X L L' h σ

/-- The sign `(-1)^(number of model slots)`. -/
noncomputable def sgn (σ : Fin 4 × Fin 2 → Bool) : ℝ :=
  ∏ k : Fin 4 × Fin 2, if σ k then -1 else 1

theorem sum_sgn : ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ = 0 := by
  unfold sgn
  rw [← Fintype.prod_sum (fun (_ : Fin 4 × Fin 2) (b : Bool) => if b then (-1 : ℝ) else 1)]
  simp

open Classical in
/-- `S^4` with the slot expansion. -/
theorem Sv_pow_four (z X L L' : ℕ) (h : ℤ) :
    Sv z X L L' h ^ 4 = ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * Inner z X L L' h σ := by
  unfold Inner
  -- S as a single sum over pairs
  have hS : Sv z X L L' h = ∑ y ∈ VV X L L',
      (if (y.2 : ℤ) - y.1 = h then 1 else 0) * (Dz z L y.1 * Dz z L' y.2) := by
    unfold Sv Expand.S VV
    rw [sum_product]
    refine sum_congr rfl fun v _ => sum_congr rfl fun v' _ => ?_
    split_ifs <;> simp
  rw [hS, pow_succ, pow_succ, pow_succ, pow_one]
  rw [show (∑ y ∈ VV X L L', (if (y.2 : ℤ) - y.1 = h then (1 : ℝ) else 0) *
      (Dz z L y.1 * Dz z L' y.2)) *
      (∑ y ∈ VV X L L', (if (y.2 : ℤ) - y.1 = h then (1 : ℝ) else 0) * (Dz z L y.1 * Dz z L' y.2)) *
      (∑ y ∈ VV X L L', (if (y.2 : ℤ) - y.1 = h then (1 : ℝ) else 0) * (Dz z L y.1 * Dz z L' y.2)) *
      (∑ y ∈ VV X L L', (if (y.2 : ℤ) - y.1 = h then (1 : ℝ) else 0) * (Dz z L y.1 * Dz z L' y.2)) =
      ∏ _i : Fin 4, ∑ y ∈ VV X L L', (if (y.2 : ℤ) - y.1 = h then (1 : ℝ) else 0) *
        (Dz z L y.1 * Dz z L' y.2) by
    rw [Fin.prod_univ_four]]
  rw [prod_univ_sum]
  conv_rhs => simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 4 × Fin 2 → Bool)))]
  refine sum_congr rfl fun x _ => ?_
  -- expand prod_i (ind_i * (B - Bz)(B' - Bz')) over the eight slots
  have slot : ∀ i : Fin 4, (if ((x i).2 : ℤ) - (x i).1 = h then (1 : ℝ) else 0) *
      (Dz z L (x i).1 * Dz z L' (x i).2) =
      (if ((x i).2 : ℤ) - (x i).1 = h then (1 : ℝ) else 0) *
        ∏ j : Fin 2, ∑ b : Bool, (if b then (-1 : ℝ) else 1) *
          W z b (if j = 0 then L else L') (if j = 0 then (x i).1 else (x i).2) := by
    intro i
    simp [Fin.prod_univ_two, Dz, W]
    ring
  simp_rw [slot, prod_mul_distrib]
  have expand : ∏ i : Fin 4, ∏ j : Fin 2, ∑ b : Bool, (if b then (-1 : ℝ) else 1) *
      W z b (if j = 0 then L else L') (if j = 0 then (x i).1 else (x i).2) =
      ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * ∏ i : Fin 4,
        (W z (σ (i, 0)) L (x i).1 * W z (σ (i, 1)) L' (x i).2) := by
    rw [← Fintype.prod_prod_type']
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun σ _ => ?_
    unfold sgn
    rw [prod_mul_distrib]
    congr 1
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    simp [Fin.prod_univ_two]
  rw [expand, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_mul_distrib]
  ring

/-- Lemma 1 of almost.tex for the 256 eighteen-form sums, with the local
factor estimate: every `T_sigma` is within `O(1/z) Y^7/Delta^6` of a common
main term (the volume and congruence fraction times the local factors
through `z`, which do not depend on `sigma`). -/
def Forms18 : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ᶠ z : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∃ Mz : ℝ,
    ∀ σ : Fin 4 × Fin 2 → Bool, |Tσ z X σ - Mz| ≤ C / z * (Y X ^ 7 / (Δ X : ℝ) ^ 6)

theorem sgn_abs (σ : Fin 4 × Fin 2 → Bool) : |sgn σ| = 1 := by
  unfold sgn; rw [abs_prod]
  exact prod_eq_one fun k _ => by split_ifs <;> simp

theorem fourth_sum_eq (z X : ℕ) :
    (Δ X : ℝ) ^ 2 / Y X ^ 3 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      bL L * bL L' * Jw X L L' h * ((Δ X : ℝ) / Y X * |Sv z X L L' h|) ^ 4 =
    (Δ X : ℝ) ^ 6 / Y X ^ 7 * ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * Tσ z X σ := by
  have Yp := Y_pos X
  set d : ℝ := (Δ X : ℝ) / Y X
  have inner : ∀ L L' h, bL L * bL L' * Jw X L L' h * (d * |Sv z X L L' h|) ^ 4 =
      d ^ 4 * ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * (bL L * bL L' * Jw X L L' h * Inner z X L L' h σ) := by
    intro L L' h
    rw [mul_pow, show |Sv z X L L' h| ^ 4 = Sv z X L L' h ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
    rw [Sv_pow_four]
    simp only [mul_sum]
    exact sum_congr rfl fun σ _ => by ring
  set c1 : ℝ := (Δ X : ℝ) ^ 2 / Y X ^ 3
  set f : ℕ → ℕ → ℤ → (Fin 4 × Fin 2 → Bool) → ℝ := fun L L' h σ =>
    sgn σ * (bL L * bL L' * Jw X L L' h * Inner z X L L' h σ)
  have swap : ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, ∑ σ : Fin 4 × Fin 2 → Bool, f L L' h σ =
      ∑ σ : Fin 4 × Fin 2 → Bool, ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, f L L' h σ := by
    calc _ = ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ σ : Fin 4 × Fin 2 → Bool, ∑ h ∈ Hsm X, f L L' h σ :=
          sum_congr rfl fun L _ => sum_congr rfl fun L' _ => sum_comm
      _ = ∑ L ∈ Lset X, ∑ σ : Fin 4 × Fin 2 → Bool, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, f L L' h σ :=
          sum_congr rfl fun L _ => sum_comm
      _ = _ := sum_comm
  have T : ∀ σ, sgn σ * Tσ z X σ = ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, f L L' h σ := by
    intro σ; unfold Tσ; simp only [f, mul_sum]
  calc c1 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
        bL L * bL L' * Jw X L L' h * (d * |Sv z X L L' h|) ^ 4
      = c1 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, d ^ 4 * ∑ σ : Fin 4 × Fin 2 → Bool,
          f L L' h σ := by simp_rw [inner]; rfl
    _ = c1 * d ^ 4 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X, ∑ σ : Fin 4 × Fin 2 → Bool,
          f L L' h σ := by simp only [mul_sum]; ring_nf
    _ = (Δ X : ℝ) ^ 6 / Y X ^ 7 * ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * Tσ z X σ := by
        rw [swap]; simp_rw [T]
        congr 1
        simp only [c1, d]; field_simp

/-- `Fourth` from the eighteen-form estimate. -/
theorem fourth_of (h18 : Forms18) : Fourth := by
  obtain ⟨C, hC, hf⟩ := h18
  intro η hη
  filter_upwards [hf, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (256 * C / η + 1)] with z hz hz1 hzb
  filter_upwards [hz] with X ⟨Mz, hM⟩
  rw [fourth_sum_eq]
  have Yp := Y_pos X
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  have zr : (0 : ℝ) < z := by exact_mod_cast hz1
  have cancel : ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * Tσ z X σ =
      ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * (Tσ z X σ - Mz) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_sgn, zero_mul, sub_zero]
  rw [cancel]
  have bound : |∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * (Tσ z X σ - Mz)| ≤
      256 * (C / z * (Y X ^ 7 / (Δ X : ℝ) ^ 6)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ : Fin 4 × Fin 2 → Bool, |sgn σ * (Tσ z X σ - Mz)|
        ≤ ∑ _σ : Fin 4 × Fin 2 → Bool, C / z * (Y X ^ 7 / (Δ X : ℝ) ^ 6) := by
          refine sum_le_sum fun σ _ => ?_
          rw [abs_mul, sgn_abs, one_mul]; exact hM σ
      _ = 256 * (C / z * (Y X ^ 7 / (Δ X : ℝ) ^ 6)) := by
          rw [sum_const, card_univ]; simp
  have : (Δ X : ℝ) ^ 6 / Y X ^ 7 * ∑ σ : Fin 4 × Fin 2 → Bool, sgn σ * (Tσ z X σ - Mz) ≤
      (Δ X : ℝ) ^ 6 / Y X ^ 7 * (256 * (C / z * (Y X ^ 7 / (Δ X : ℝ) ^ 6))) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans bound) (by positivity)
  have key : (Δ X : ℝ) ^ 6 / Y X ^ 7 * (256 * (C / z * (Y X ^ 7 / (Δ X : ℝ) ^ 6))) =
      256 * C / z := by field_simp
  rw [key] at this
  have : 256 * C / (z : ℝ) ≤ η := by
    rw [div_le_iff₀ zr]
    have := (div_le_iff₀ hη).mp (show 256 * C / η ≤ (z : ℝ) by linarith)
    linarith
  linarith

end Review.Almost
