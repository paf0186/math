/- Source: claude-young-review, Review/Almost/FormsMat.lean. -/
import WithBV.Review.Forms

/-! The 18 almost.tex forms as a matrix, with the power-of-two facts in
`Fin` form, checked by `decide`. -/

namespace Review.Almost

/-- Entry `(i, k)` of the linear part of form `i`. -/
def Mf (i : Fin 18) (k : Fin 7) : ℤ := (Review.Forms.almostForms.getD i []).getD k 0

def isPow2 (n : ℤ) : Bool := (List.range 12).any fun e => n.natAbs == 2 ^ e

theorem Mf_row : ∀ i : Fin 18, ∃ k : Fin 7, isPow2 (Mf i k) = true := by decide

theorem Mf_minor : ∀ i j : Fin 18, i ≠ j → ∃ k l : Fin 7,
    isPow2 (Mf i k * Mf j l - Mf i l * Mf j k) = true := by decide

theorem cast_pow2_ne {p : ℕ} [hp : Fact p.Prime] (hodd : p ≠ 2) {n : ℤ}
    (h : isPow2 n = true) : (n : ZMod p) ≠ 0 := by
  unfold isPow2 at h
  obtain ⟨e, -, he⟩ := List.any_eq_true.mp h
  have he' : n.natAbs = 2 ^ e := by simpa using he
  intro hz
  have : ((n.natAbs : ℤ) : ZMod p) = 0 := by
    rcases Int.natAbs_eq n with h1 | h1
    · rw [← h1]; exact hz
    · have : (n : ZMod p) = -((n.natAbs : ℤ) : ZMod p) := by
        conv_lhs => rw [h1]
        push_cast; ring
      rw [this] at hz; simpa using hz
  rw [he'] at this
  push_cast at this
  have two : (2 : ZMod p) ≠ 0 := by
    intro h2
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
    exact hodd this
  exact two (pow_eq_zero_iff (n := e) (by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; simp at this
    · exact h0.ne') |>.mp this)

end Review.Almost
