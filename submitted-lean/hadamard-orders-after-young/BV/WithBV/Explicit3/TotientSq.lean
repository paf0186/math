/- Source: claude-lean-analytic, Young/Explicit3/TotientSq.lean. -/
/-
`q ≤ 2 φ(q)²`: copied unchanged (namespace renamed) from claude-lean-scout's
~/young-work/lean-scout/lean/Scout/Totient.lean (commit 0058962). Mathlib only.
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! `φ(q) ≥ √(q/2)`, in the squared form `q ≤ 2 φ(q)^2`. -/

namespace Young.Explicit3.ScoutTotient

private theorem prime_pow_case (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    p ^ k ≤ 2 * (p ^ k).totient ^ 2 ∧ (Odd (p ^ k) → p ^ k ≤ (p ^ k).totient ^ 2) := by
  rw [Nat.totient_prime_pow hp hk]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hp2 := hp.two_le
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
  have key : p ^ (j + 1) ≤ p ^ j * (p ^ j * (p - 1) ^ 2) + p ^ j * (p ^ j * (p - 1) ^ 2)
      ∧ (3 ≤ p → p ^ (j + 1) ≤ p ^ j * (p ^ j * (p - 1) ^ 2)) := by
    rw [pow_succ]
    constructor
    · have h1 : p ≤ (p - 1) ^ 2 + (p - 1) ^ 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
        rw [show m + 2 - 1 = m + 1 by omega]; nlinarith
      calc p ^ j * p ≤ p ^ j * ((p - 1) ^ 2 + (p - 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ ≤ p ^ j * (p ^ j * (p - 1) ^ 2) + p ^ j * (p ^ j * (p - 1) ^ 2) := by
          rw [mul_add]; gcongr <;> exact Nat.le_mul_of_pos_left _ hpj
    · intro hp3
      have h1 : p ≤ (p - 1) ^ 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
        simp only [show m + 3 - 1 = m + 2 by omega]; nlinarith
      calc p ^ j * p ≤ p ^ j * (p - 1) ^ 2 := Nat.mul_le_mul_left _ h1
        _ ≤ p ^ j * (p ^ j * (p - 1) ^ 2) := by
          gcongr; exact Nat.le_mul_of_pos_left _ hpj
  refine ⟨by nlinarith [key.1], fun hodd => ?_⟩
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with rfl | h
    · exact absurd hodd (by simp [Nat.not_odd_iff_even, Nat.even_pow])
    · obtain ⟨m, rfl⟩ := h; omega
  nlinarith [key.2 hp3]

/-- `q ≤ 2 φ(q)^2` for every `q`, and `q ≤ φ(q)^2` for odd `q`. -/
theorem le_two_mul_totient_sq (q : ℕ) :
    q ≤ 2 * q.totient ^ 2 ∧ (Odd q → q ≤ q.totient ^ 2) := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact prime_pow_case p k hp hk
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab]
    have hodd : Odd a ∨ Odd b := by
      by_contra hne
      rw [not_or] at hne
      simp only [Nat.not_odd_iff_even] at hne
      have h := Nat.dvd_gcd hne.1.two_dvd hne.2.two_dvd
      rw [hab] at h
      norm_num at h
    constructor
    · rcases hodd with h | h
      · calc a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul (iha.2 h) ihb.1
          _ = 2 * (a.totient * b.totient) ^ 2 := by ring
      · calc a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 := Nat.mul_le_mul iha.1 (ihb.2 h)
          _ = 2 * (a.totient * b.totient) ^ 2 := by ring
    · intro hab_odd
      have ha' : Odd a := (Nat.odd_mul.mp hab_odd).1
      have hb' : Odd b := (Nat.odd_mul.mp hab_odd).2
      calc a * b ≤ a.totient ^ 2 * b.totient ^ 2 := Nat.mul_le_mul (iha.2 ha') (ihb.2 hb')
        _ = (a.totient * b.totient) ^ 2 := by ring

end Young.Explicit3.ScoutTotient
