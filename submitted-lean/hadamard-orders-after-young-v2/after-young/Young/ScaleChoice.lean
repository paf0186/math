import Young.Endpoint

namespace Young

theorem chooseScale (x p s k : ℕ) (hs : 128 ≤ s) (lo : 2^(s^2) ≤ x)
    (hi : x < 2^((s+1)^2)) (pl : 2^(4*s) ≤ p) (ph : p^10 ≤ x) (hk : 2^k ≤ s) :
    ∃ Q : ℕ, 2^(s^2/2) ≤ Q ∧ Q ≤ 2^(2*s^2) ∧ 8*2^s < Q ∧
      64*(p*(16*Q*2^s+6*2^s)) ≤ x ∧ 48*(2^s)^2*2^k ≤ 8*p ∧ x ≤ 4096*p*Q*2^s := by
  have sq : 128*s ≤ s^2 := by nlinarith
  have up : (s+1)^2 ≤ 2*s^2 := by nlinarith
  have hx := hi.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) up)
  have pu : p ≤ 2^(s^2/4) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    rw [← pow_mul]
    exact (ph.trans hx).trans (Nat.pow_le_pow_right (by decide) (by omega))
  let d := 2048*p*2^s
  let Q := x/d
  have pp : 0 < p := lt_of_lt_of_le (by positivity) pl
  have dp : 0 < d := by unfold d; positivity
  have ql : 2^(s^2/2) ≤ Q := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    calc
      _ ≤ 2^(s^2/2)*(2^11*2^(s^2/4)*2^s) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2048 pu))
      _ ≤ x := by
        simp only [← pow_add]
        exact (Nat.pow_le_pow_right (by decide) (by omega)).trans lo
  have qp : 0 < Q := lt_of_lt_of_le (by positivity) ql
  refine ⟨Q,ql,(Nat.div_le_self _ _).trans hx,?_,?_,?_,?_⟩
  · change 2^3*2^s < Q
    rw [← pow_add]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) ql
  · have le := Nat.mul_le_mul_right (2^s) qp
    calc
      _ ≤ Q*d := by
        unfold d
        nlinarith only [Nat.mul_le_mul_left p le, Nat.zero_le (p*Q*2^s)]
      _ ≤ x := Nat.div_mul_le_self _ _
  · calc
      _ ≤ 2^6*(2^s)^2*2^s := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
          (hk.trans Nat.lt_two_pow_self.le)
      _ ≤ p := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact (Nat.pow_le_pow_right (by decide) (by omega)).trans pl
      _ ≤ 8*p := by omega
  · calc
      x ≤ d*(Q+1) := (Nat.lt_mul_div_succ x dp).le
      _ ≤ d*(2*Q) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by unfold d; ring

end Young
