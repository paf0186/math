/- Source: claude-young-review, Review/Almost/QParam.lean. -/
import WithBV.Review.Elementary

/-!
# Parametrizing the solutions of `qL - q'L' = 2h` (almost.tex Section 3)

All solutions with `q` in one class modulo `D` (coprime to `L'/g`) lie on
one line `q = q1 + D (L'/g) t`, `q' = q1' + D (L/g) t`, as in Young's
Section 6.
-/

namespace Review.Almost.QParam

theorem line (L L' D : ℕ) (hL : 0 < L) (hL' : 0 < L')
    (hD : Nat.Coprime D (L' / Nat.gcd L L')) (q q1 q' q1' : ℤ)
    (e : q * L - q' * L' = q1 * L - q1' * L') (hq : (D : ℤ) ∣ q - q1) :
    ∃ t : ℤ, q = q1 + (D * (L' / Nat.gcd L L') : ℕ) * t ∧
      q' = q1' + (D * (L / Nat.gcd L L') : ℕ) * t := by
  set g := Nat.gcd L L'
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ hL
  set l := L / g
  set l' := L' / g
  have hLg : L = g * l := (Nat.mul_div_cancel' (Nat.gcd_dvd_left L L')).symm
  have hLg' : L' = g * l' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right L L')).symm
  have cop : Nat.Coprime l l' := Nat.coprime_div_gcd_div_gcd gpos
  have l'pos : 0 < l' := Nat.div_pos (Nat.gcd_le_right _ hL') gpos
  -- (q - q1) l = (q' - q1') l'
  have e2 : (q - q1) * l = (q' - q1') * l' := by
    have : ((q - q1) * l - (q' - q1') * l') * g = 0 := by
      have e' := e
      rw [hLg, hLg'] at e'
      push_cast at e'
      linear_combination e'
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (by exact_mod_cast gpos.ne')
  have d1 : (l' : ℤ) ∣ q - q1 := by
    have : (l' : ℤ) ∣ (q - q1) * l := ⟨q' - q1', by rw [e2]; ring⟩
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using cop.symm)).dvd_of_dvd_mul_right this
  have d2 : ((D * l' : ℕ) : ℤ) ∣ q - q1 := by
    push_cast
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hD)).mul_dvd hq d1
  obtain ⟨t, ht⟩ := d2
  refine ⟨t, by linarith, ?_⟩
  have : (q' - q1') * l' = ((D * l : ℕ) : ℤ) * t * l' := by
    rw [← e2, ht]; push_cast; ring
  have := mul_right_cancel₀ (by exact_mod_cast l'pos.ne' : (l' : ℤ) ≠ 0) this
  linarith

end Review.Almost.QParam
