import Young.TwoDefs

namespace Young.Explicit.Two

theorem quotient_bits {s q P m : ℕ} (lo : 100000 ≤ s) (ql : 2^(s-6) ≤ q)
    (qh : q < 2^(s-4)) (small : P < 2^(9*(s/16))) (eq : q = P + 2^(s/16)*m) :
    0 < m ∧ (9*s+9)/10 ≤ m.log2+1 ∧ m.log2+1 ≤ s-s/16-4 := by
  have ps := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 9*(s/16) ≤ s-7 by omega))
  rw [show s-6 = s-7+1 by omega,pow_succ] at ql
  have lower : 2^((9*s+9)/10) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (s/16))
    rw [← pow_add]
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show s/16+(9*s+9)/10 ≤ s-7 by omega))
    omega
  have upper : m < 2^(s-s/16-4) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(s/16))
    rw [← pow_add,show s/16+(s-s/16-4) = s-4 by omega]
    omega
  have mp := (Nat.two_pow_pos _).trans_le lower
  have := (Nat.le_log2 mp.ne').mpr lower
  exact ⟨mp,by omega,(Nat.log2_lt mp.ne').mpr upper⟩

theorem split_odd {s z : ℕ} (lo : 100000 ≤ s) (zl : 2^(s-1) ≤ z) (zh : z < 2^s) :
    ∃ q y : ℕ, Odd q ∧ 1 ≤ y ∧ y ≤ 32 ∧ z = 16*q+y ∧ 2^(s-6) ≤ q ∧ q < 2^(s-4) := by
  have l : 2^2 ≤ 2^(s-6) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show s-1 = s-6+5 by omega,pow_add] at zl
  have h : 2^s = 2^(s-4)*2^4 := by rw [← pow_add]; congr 1; omega
  rw [h] at zh
  let a := (z-17)/32
  let y := (z-17)%32+1
  refine ⟨2*a+1,y,⟨a,rfl⟩,?_⟩
  unfold a y
  omega

end Young.Explicit.Two
