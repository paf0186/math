/- Source: claude-review-base, Young/FM/Forms18.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Local

/-! The eighteen forms of four-density.tex Section "Replacing the two small
prime weights", in the variables `(L, L', h, v₁, v₂, v₃, v₄)`:
`L-1, L'-1` and, for each `i`, `2v_i-1, 2L-2v_i-1, 2(v_i+h)-1, 2L'-2(v_i+h)-1`. -/

open Finset

namespace Young.FM

/-- Integer linear parts. Index `0` is `L-1`, `1` is `L'-1`, and `2 + 4 i + r`
is the `r`-th form of block `i`. -/
def coef : Fin 18 → Fin 7 → ℤ := fun f k =>
  if f.val = 0 then (if k.val = 0 then 1 else 0)
  else if f.val = 1 then (if k.val = 1 then 1 else 0)
  else
    let i := (f.val - 2) / 4
    let r := (f.val - 2) % 4
    let v := 3 + i
    if r = 0 then (if k.val = v then 2 else 0)
    else if r = 1 then (if k.val = 0 then 2 else if k.val = v then -2 else 0)
    else if r = 2 then (if k.val = v then 2 else if k.val = 2 then 2 else 0)
    else (if k.val = 1 then 2 else if k.val = v then -2 else if k.val = 2 then -2 else 0)

def const : Fin 18 → ℤ := fun _ => -1

def good (m : ℤ) : Prop := m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2 ∨ m = 4 ∨ m = -4

instance (m : ℤ) : Decidable (good m) := by unfold good; infer_instance

theorem coef_one : ∀ f : Fin 18, ∃ k : Fin 7, good (coef f k) := by decide

theorem coef_two : ∀ f g : Fin 18, f ≠ g → ∃ k l : Fin 7,
    good (coef f k * coef g l - coef f l * coef g k) := by decide

section modp
variable {p : ℕ} [hp : Fact p.Prime]

lemma good_ne_zero (hp2 : p ≠ 2) {m : ℤ} (hm : good m) : (m : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have pp := hp.out
  have h4 : (p:ℤ) ∣ 4 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dvd_trans h (by norm_num)
    · exact dvd_trans h (by norm_num)
    · exact dvd_trans h (by norm_num)
    · exact dvd_trans h (by norm_num)
    · exact h
    · exact dvd_trans h (by norm_num)
  have : p ∣ 4 := by exact_mod_cast h4
  have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) this
  interval_cases p <;> simp_all <;> norm_num at pp

lemma dot_single {n : ℕ} (a : Fin n → ZMod p) (k : Fin n) (α : ZMod p) :
    dot a (Pi.single k α) = a k * α := by
  unfold dot
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

lemma one_of_ne {n : ℕ} (a : Fin n → ZMod p) (k : Fin n) (h : a k ≠ 0) :
    ∃ u, dot a u = 1 :=
  ⟨Pi.single k (a k)⁻¹, by rw [dot_single, mul_inv_cancel₀ h]⟩

lemma two_of_minor {n : ℕ} (a a' : Fin n → ZMod p) (k l : Fin n)
    (h : a k * a' l - a l * a' k ≠ 0) :
    ∃ u w, dot a u = 1 ∧ dot a' u = 0 ∧ dot a w = 0 ∧ dot a' w = 1 := by
  set Δ := a k * a' l - a l * a' k
  refine ⟨Pi.single k (a' l / Δ) + Pi.single l (-(a' k) / Δ),
    Pi.single k (-(a l) / Δ) + Pi.single l (a k / Δ), ?_, ?_, ?_, ?_⟩ <;>
  · rw [dot_add, dot_single, dot_single]; field_simp; ring

/-- The eighteen forms modulo an odd prime. -/
noncomputable def forms18 (hp2 : p ≠ 2) : Family p 7 (Fin 18) where
  A f k := (coef f k : ZMod p)
  B f := (const f : ZMod p)
  one f := by
    obtain ⟨k, hk⟩ := coef_one f
    exact one_of_ne _ k (good_ne_zero hp2 hk)
  two f g hfg := by
    obtain ⟨k, l, hkl⟩ := coef_two f g hfg
    apply two_of_minor _ _ k l
    have := good_ne_zero (p := p) hp2 hkl
    push_cast at this
    exact this

end modp

end Young.FM
