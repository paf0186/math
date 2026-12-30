import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Young.Walsh
import Mathlib.Analysis.Complex.Basic

open Finset
namespace Young.Scalar

variable {I J G : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype G] [AddCommGroup G] [DecidableEq G]

def sample (χ : G → ℂ) (x : G → ℂ) := ∑ t, x t * χ t

def Periodic (y : I → J → G → ℂ) : Prop :=
  ∀ d, ∑ i, ∑ j, ∑ t, y i j (d+t) * star (y i j t) =
    if d = 0 then (Fintype.card I:ℂ)*Fintype.card J*Fintype.card G else 0

omit [DecidableEq G] in
theorem sample_sq (χ x : G → ℂ) (diff : ∀ a b, χ (a+b) * star (χ b) = χ a) :
    sample χ x * star (sample χ x) =
      ∑ d, χ d * ∑ t, x (d+t) * star (x t) := by
  unfold sample
  rw [star_sum,sum_mul_sum,sum_comm]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun a => x a * χ a * star (x t * χ t))]
  apply sum_congr rfl
  intro d _
  change x (d+t) * χ (d+t) * star (x t * χ t) = _
  rw [star_mul', ← diff d t]
  ring

omit [DecidableEq J] in
theorem periodic_energy (y : I → J → G → ℂ) (hy : Periodic y)
    (χ : G → ℂ) (unit : χ 0 = 1) (diff : ∀ a b, χ (a+b) * star (χ b) = χ a) :
    ∑ i, ∑ j, sample χ (y i j) * star (sample χ (y i j)) =
      (Fintype.card I:ℂ)*Fintype.card J*Fintype.card G := by
  simp_rw [sample_sq χ _ diff]
  rw [show (∑ i, ∑ j, ∑ d, χ d * ∑ t, y i j (d+t) * star (y i j t)) =
      ∑ d, χ d * ∑ i, ∑ j, ∑ t, y i j (d+t) * star (y i j t) by
    simp_rw [mul_sum]
    rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset I))]
    exact sum_congr rfl (fun _ _ => sum_comm)]
  unfold Periodic at hy
  simp_rw [hy]
  simp [unit]

theorem input_energy (W : J → J → ℂ) (z : J → ℂ) (x : I → J → ℂ)
    (hW : ∀ j k, ∑ a, W a j * star (W a k) = if j = k then (Fintype.card J : ℂ) else 0)
    (hz : ∀ j, z j * star (z j) = 1)
    (y : I → J → G → ℂ) (hy : Periodic y)
    (χ : G → ℂ) (unit : χ 0 = 1) (diff : ∀ a b, χ (a+b) * star (χ b) = χ a)
    (join : ∀ i a, sample χ (y i a) = concat W z x i a) [Nonempty J] :
    ∑ i, ∑ j, ‖x i j‖^2 = (Fintype.card I:ℝ)*Fintype.card G := by
  have h := periodic_energy y hy χ unit diff
  simp_rw [join,concat_row_norm W z x hW hz,← mul_sum] at h
  rw [mul_comm (Fintype.card I:ℂ),mul_assoc] at h
  have eq := mul_left_cancel₀ (show (Fintype.card J:ℂ) ≠ 0 by exact_mod_cast
    (Fintype.card_pos (α := J)).ne') h
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.star_def,
    Complex.ofReal_pow] using eq

omit [DecidableEq J] in
theorem grid_bound (x : I → J → ℂ) (N : ℕ)
    (energy : ∑ i, ∑ j, ‖x i j‖^2 = (Fintype.card I:ℝ)*N)
    (i : I) (j : J) {L : ℝ} (lower : L ≤ ‖x i j‖^2) :
    L ≤ (Fintype.card I:ℝ)*N := by
  rw [← energy]
  exact lower.trans ((single_le_sum (f := fun a => ‖x i a‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun b => ∑ a, ‖x b a‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)))

theorem grid_obstruction (W : J → J → ℂ) (z : J → ℂ) (x : I → J → ℂ)
    (hW : ∀ j k, ∑ a, W a j * star (W a k) = if j = k then (Fintype.card J : ℂ) else 0)
    (hz : ∀ j, z j * star (z j) = 1)
    (y : I → J → G → ℂ) (hy : Periodic y)
    (χ : G → ℂ) (unit : χ 0 = 1) (diff : ∀ a b, χ (a+b) * star (χ b) = χ a)
    (join : ∀ i a, sample χ (y i a) = concat W z x i a)
    (i : I) (j : J) {p c : ℝ} (hp : 0 ≤ p)
    (pos : 0 ≤ c*Real.sqrt p*Real.log (Real.log p))
    (grid : c*Real.sqrt p*Real.log (Real.log p) ≤ ‖x i j‖) :
    c^2*p*(Real.log (Real.log p))^2 ≤ (Fintype.card I:ℝ)*Fintype.card G := by
  let _ : Nonempty J := ⟨j⟩
  apply grid_bound x _ (input_energy W z x hW hz y hy χ unit diff join) i j
  simpa only [mul_pow,Real.sq_sqrt hp] using pow_le_pow_left₀ pos grid 2

end Young.Scalar
