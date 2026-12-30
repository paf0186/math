/- Source: claude-young-review, Review/Lemma1/Cong.lean. -/
import WithBV.Review.Lemma1.Rep

/-!
# The congruence conditions as phases on the forms

`cong Δ x` is the indicator of 11 conditions `m_c | kap_c(x)`, each `kap_c`
a difference of two forms divided by two (or `(psi_0 - 1)/2` for `L` odd).
-/

open Finset Real ComplexConjugate

namespace Review.Lemma1

open Review.Almost

/-- The modulus of condition `c`. -/
def mc (Δ : ℕ) : Fin 11 → ℕ := ![2, 2 * Δ, Δ, Δ, Δ, Δ, Δ, Δ, Δ, Δ, Δ]

/-- The two forms of condition `c` (the second unused for `c = 0`). -/
def cA : Fin 11 → Fin 18 := ![0, 0, 4, 2, 6, 10, 14, 4, 8, 12, 16]
def cB : Fin 11 → Fin 18 := ![0, 1, 2, 0, 0, 0, 0, 1, 1, 1, 1]

/-- `kap_c(x)`: `L - 1`, `L - L'`, `h`, `v_i - L`, `v_i + h - L'`. -/
def kap (c : Fin 11) (x : Fin 7 → ℤ) : ℤ :=
  ![x 0 - 1, x 0 - x 1, x 2, x 3 - x 0, x 4 - x 0, x 5 - x 0, x 6 - x 0,
    x 3 + x 2 - x 1, x 4 + x 2 - x 1, x 5 + x 2 - x 1, x 6 + x 2 - x 1] c

theorem kap_forms (c : Fin 11) (x : Fin 7 → ℤ) :
    2 * kap c x = (if c = 0 then psiZ Mf x 0 - 1 else psiZ Mf x (cA c) - psiZ Mf x (cB c)) := by
  simp only [psiZ, Mf_eq_T, Fin.sum_univ_seven]
  fin_cases c <;> simp [kap, cA, cB, MfT] <;> ring

theorem cong_eq (Δ : ℕ) (x : Fin 7 → ℤ) :
    cong Δ x = if (∀ c : Fin 11, ((mc Δ c : ℕ) : ℤ) ∣ kap c x) then 1 else 0 := by
  unfold cong congA congV
  rw [prod_boole, ite_zero_mul_ite_zero, one_mul]
  congr 1
  apply propext
  have odd : Odd (x 0) ↔ (2 : ℤ) ∣ x 0 - 1 := by
    rw [Int.odd_iff, Int.dvd_iff_emod_eq_zero]; omega
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero_pi, mem_univ, true_imp_iff, IsEmpty.forall_iff]
  simp only [mc, kap, vi, odd]
  simp [Fin.forall_fin_succ, Fin.succ]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨d0, e0⟩, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, e3⟩⟩
    refine ⟨a, b, c, d0, d1, d2, d3, ?_, ?_, ?_, ?_⟩ <;> assumption
  · rintro ⟨a, b, c, d0, d1, d2, d3, e0, e1, e2, e3⟩
    exact ⟨⟨a, b, c⟩, ⟨d0, e0⟩, ⟨d1, e1⟩, ⟨d2, e2⟩, ⟨d3, e3⟩⟩

/-- `e(t) = exp(2 pi i t)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

theorem ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; push_cast; ring_nf

theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee; rw [Complex.norm_exp]; simp

theorem ph_eq (β : ℝ) (n : ℤ) : ph β n = ee (β * n) := by
  unfold ph ee; push_cast; ring_nf

/-- `1[m | k] = E_{a mod m} e(a k / m)`. -/
theorem ind_dvd_avg (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    (if (m : ℤ) ∣ k then (1 : ℂ) else 0) = avg fun a : Fin m => ee ((a : ℝ) * k / m) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  set ζ : ℂ := ee ((k : ℝ) / m)
  have pw : ∀ a : ℕ, ee ((a : ℝ) * k / m) = ζ ^ a := by
    intro a
    simp only [ζ, ee, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  unfold avg
  rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun a => ee ((a : ℝ) * k / m)) m]
  simp only [pw]
  by_cases hd : (m : ℤ) ∣ k
  · rw [if_pos hd]
    obtain ⟨c, hc⟩ := hd
    have : ζ = 1 := by
      simp only [ζ, ee]
      rw [Complex.exp_eq_one_iff]
      refine ⟨c, ?_⟩
      rw [hc]; push_cast; field_simp
    simp only [this, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg hd]
    have h1 : ζ ≠ 1 := by
      intro h
      simp only [ζ, ee] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
      apply hd
      refine ⟨n, ?_⟩
      have : ((k : ℝ) / m : ℂ) = n := by
        have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have := hn
        rw [show (2 * ↑π * Complex.I * ((k : ℝ) / m : ℝ) : ℂ) = ((k : ℝ) / m : ℂ) * (2 * π * Complex.I) by
          push_cast; ring] at this
        exact mul_right_cancel₀ hpi this
      have : (k : ℝ) / m = n := by exact_mod_cast this
      have : (k : ℝ) = m * n := by field_simp at this; linarith
      exact_mod_cast this
    have hm' : ζ ^ m = 1 := by
      rw [← pw m]
      simp only [ee]
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; field_simp⟩
    rw [geom_sum_eq h1, hm']
    simp

theorem prod_avg {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (f : ∀ i, κ i → ℂ) :
    ∏ i, avg (f i) = avg (fun a : (∀ i, κ i) => ∏ i, f i (a i)) := by
  unfold avg
  rw [prod_mul_distrib, prod_univ_sum, Fintype.piFinset_univ, Fintype.card_pi]
  push_cast
  rw [prod_inv_distrib]

theorem ee_sum {ι : Type*} (s : Finset ι) (t : ι → ℝ) : ∏ i ∈ s, ee (t i) = ee (∑ i ∈ s, t i) := by
  unfold ee
  rw [← Complex.exp_sum]
  congr 1; push_cast; rw [mul_sum]

/-- `cong` as an average of phases. -/
theorem cong_avg (Δ : ℕ) (hΔ : 1 ≤ Δ) (x : Fin 7 → ℤ) :
    cong Δ x = avg (fun a : (c : Fin 11) → Fin (mc Δ c) =>
      ∏ c, ee ((a c : ℝ) * kap c x / (mc Δ c : ℕ))) := by
  have hm : ∀ c, 1 ≤ mc Δ c := by intro c; fin_cases c <;> simp [mc] <;> omega
  classical
  rw [cong_eq]
  rw [← prod_avg (fun c (b : Fin (mc Δ c)) => ee ((b : ℝ) * kap c x / (mc Δ c : ℕ)))]
  rw [← prod_congr rfl fun c _ => ind_dvd_avg _ (hm c) (kap c x)]
  simp [Fintype.prod_boole]

/-- The phase frequencies on the forms. -/
noncomputable def βj (Δ : ℕ) (a : (c : Fin 11) → Fin (mc Δ c)) (j : Fin 18) : ℝ :=
  ∑ c, ((a c : ℝ) / (2 * (mc Δ c : ℕ))) *
    ((if cA c = j then 1 else 0) - (if c ≠ 0 ∧ cB c = j then 1 else 0))

noncomputable def γa (Δ : ℕ) (a : (c : Fin 11) → Fin (mc Δ c)) : ℝ :=
  -((a 0 : ℝ) / (2 * (mc Δ 0 : ℕ)))

theorem phases_regroup (Δ : ℕ) (a : (c : Fin 11) → Fin (mc Δ c)) (x : Fin 7 → ℤ) :
    ∏ c, ee ((a c : ℝ) * kap c x / (mc Δ c : ℕ)) =
      ee (γa Δ a) * ∏ j, ph (βj Δ a j) (psiZ Mf x j) := by
  simp only [ph_eq, ee_sum, ← ee_add]
  congr 1
  have hk : ∀ c, (a c : ℝ) * kap c x / (mc Δ c : ℕ) =
      ((a c : ℝ) / (2 * (mc Δ c : ℕ))) *
        (if c = 0 then (psiZ Mf x 0 : ℝ) - 1 else (psiZ Mf x (cA c) : ℝ) - psiZ Mf x (cB c)) := by
    intro c
    have := kap_forms c x
    have e : (2 * kap c x : ℝ) =
        (if c = 0 then (psiZ Mf x 0 : ℝ) - 1 else (psiZ Mf x (cA c) : ℝ) - psiZ Mf x (cB c)) := by
      rw [show (2 * kap c x : ℝ) = ((2 * kap c x : ℤ) : ℝ) by push_cast; ring, this]
      split_ifs <;> push_cast <;> ring
    rw [← e]
    by_cases h0 : (mc Δ c : ℝ) = 0
    · simp [h0]
    · field_simp
  simp only [hk]
  set w : Fin 11 → ℝ := fun c => (a c : ℝ) / (2 * (mc Δ c : ℕ))
  set ψ : Fin 18 → ℝ := fun j => (psiZ Mf x j : ℝ)
  have inner : ∀ c, ∑ j, ((if cA c = j then (1 : ℝ) else 0) -
      (if c ≠ 0 ∧ cB c = j then 1 else 0)) * ψ j = ψ (cA c) - (if c ≠ 0 then ψ (cB c) else 0) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp [sub_mul, sum_sub_distrib]
    · simp [hc, sub_mul, sum_sub_distrib]
  have rhs : ∑ j, βj Δ a j * ψ j = ∑ c, w c * (ψ (cA c) - (if c ≠ 0 then ψ (cB c) else 0)) := by
    unfold βj
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← inner c, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  show ∑ c, w c * (if c = 0 then ψ 0 - 1 else ψ (cA c) - ψ (cB c)) = γa Δ a + ∑ j, βj Δ a j * ψ j
  rw [rhs, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun c => w c * (ψ (cA c) - _))]
  have h0 : cA 0 = 0 := rfl
  simp only [if_pos rfl, h0, ne_eq, not_true_eq_false, if_false, sub_zero, Fin.succ_ne_zero,
    not_false_eq_true, if_true]
  unfold γa
  simp only [w]
  ring

end Review.Lemma1
