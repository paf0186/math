/- Source: claude-young-review, Review/Lemma1/GVN.lean. -/
import WithBV.Review.Lemma1.Gowers

/-!
# Generalized von Neumann inequality on `(Z/P)^d`

LEMMA1.md Proposition 4.1, without the phase (the 18-form application
puts its phases on the forms' functions instead). Forms
`psi_i(x) = sum_k M_ik x_k + b_i`, `i = 0..m+1`, with target `0`: if for
each `i >= 1` some `e` has `M_i e = 0` and `M_0 e = 1`, and `|F_i| <= 1`
for `i >= 1`, then `|E_x prod_i F_i(psi_i(x))|^(2^(m+1)) <= gS (m+1) F_0`.
-/

open Finset ComplexConjugate

namespace Review.Lemma1

variable {P : ℕ} [Fact P.Prime]

/-- The affine form `x |-> sum_k M_k x_k + b`. -/
def aff {d : ℕ} (M : Fin d → ZMod P) (b : ZMod P) (x : Fin d → ZMod P) : ZMod P :=
  ∑ k, M k * x k + b

theorem aff_add {d n : ℕ} (M : Fin d → ZMod P) (b : ZMod P) (y : Fin d → ZMod P)
    (t : Fin n → ZMod P) (e : Fin n → Fin d → ZMod P) :
    aff M b (y + ∑ j, t j • e j) = aff M b y + ∑ j, t j * ∑ k, M k * e j k := by
  unfold aff
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
    mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun k j => M k * (t j * e j k))]
  have : ∀ j k, M k * (t j * e j k) = t j * (M k * e j k) := fun j k => by ring
  simp only [this]
  ring

theorem avg_const' {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) : avg (fun _ : α => c) = c := by
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- LEMMA1.md Proposition 4.1 (no phase). -/
theorem gvn {d m : ℕ} (M : Fin (m + 2) → Fin d → ZMod P) (b : Fin (m + 2) → ZMod P)
    (F : Fin (m + 2) → ZMod P → ℂ)
    (he : ∀ i : Fin (m + 1), ∃ e : Fin d → ZMod P,
      ∑ k, M i.succ k * e k = 0 ∧ ∑ k, M 0 k * e k = 1)
    (hF : ∀ (i : Fin (m + 1)) u, ‖F i.succ u‖ ≤ 1) :
    ‖avg (fun x : Fin d → ZMod P => ∏ i, F i (aff (M i) (b i) x))‖ ^ (2 ^ (m + 1)) ≤
      (gS (m + 1) (F 0)).re := by
  have : Nonempty (ZMod P) := ⟨0⟩
  choose e he0 he1 using he
  set Φ : (Fin d → ZMod P) → ℂ := fun x => ∏ i, F i (aff (M i) (b i) x)
  set v : (Fin (m + 1) → ZMod P) → (Fin d → ZMod P) := fun t => ∑ j, t j • e j
  -- average over x = average over y and t of x = y + v t
  have par : avg Φ = avg fun y => avg fun t => Φ (y + v t) := by
    rw [avg_comm]
    have : ∀ t, (avg fun y => Φ (y + v t)) = avg Φ := fun t =>
      avg_equiv (Equiv.addRight (v t)) Φ
    simp only [this, avg_const']
  set Z : (Fin d → ZMod P) → ℂ := fun y => avg fun t => Φ (y + v t)
  have hZ : ∀ y, ‖Z y‖ ^ (2 ^ (m + 1)) ≤ (gS (m + 1) (F 0)).re := by
    intro y
    have key := box m (fun u => F 0 (u + aff (M 0) (b 0) y))
      (fun i t => F i.succ (aff (M i.succ) (b i.succ) (y + v t)))
      (fun i t => hF i _)
      (fun i t s => by
        simp only [v, aff_add]
        congr 2
        rw [← Finset.sum_erase_add _ _ (mem_univ i), ← Finset.sum_erase_add _ _ (mem_univ i)]
        congr 1
        · refine sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (ne_of_mem_erase hj)]
        · simp [he0 i])
    rw [gS_translate] at key
    convert key using 3
    refine avg_congr fun t => ?_
    simp only [Φ, v, Fin.prod_univ_succ, aff_add, he1, mul_one]
    ring
  rw [par]
  have h1 : ‖avg Z‖ ≤ ravg fun y => ‖Z y‖ := norm_avg_le Z
  have h0 : 0 ≤ ravg fun y => ‖Z y‖ := by
    unfold ravg; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
  have hN : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow; omega
  calc ‖avg Z‖ ^ (2 ^ (m + 1)) ≤ (ravg fun y => ‖Z y‖) ^ (2 ^ (m + 1)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ ≤ ravg fun y => ‖Z y‖ ^ (2 ^ (m + 1)) := by
        rw [hN]; exact ravg_pow_le (fun y => norm_nonneg _) _
    _ ≤ ravg fun _ : Fin d → ZMod P => (gS (m + 1) (F 0)).re := ravg_mono hZ
    _ = _ := ravg_const _

end Review.Lemma1
