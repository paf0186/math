import Young.SieveLine

open Finset
namespace Young.Sieve

theorem line_scale {s j : ℕ} (hs : 1000 ≤ s) (jl : s^2/2 ≤ j)
    {z : Pair} (hz : z ∈ admissible (2^s) (Nat.log 2 s)) :
    let M := 2^j / step (Nat.log 2 s) z + 1
    (2^(j/64) : ℕ)^32 ≤ M ∧ M*(2^s*s) ≤ 2*2^j*commonDivisor z := by
  let l := Nat.log 2 s
  let A := step l z
  let d := commonDivisor z
  have ap : 0 < A := step_pos hz
  have dv : d ∣ slope z.2 := Nat.gcd_dvd_right _ _
  have h := (mem_product.mp (mem_filter.mp hz).1).2
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp h).1
  obtain ⟨ul,uh⟩ := mem_Icc.mp hu
  have vh := (mem_Icc.mp hv).2
  have lo : 2^s ≤ slope z.2 := ul.trans (Nat.le_add_right _ _)
  have hi : slope z.2 ≤ 8*2^s := by unfold slope; omega
  have ll : 2^l ≤ s := Nat.pow_log_le_self 2 (by omega)
  have lh : s ≤ 2*2^l := by
    rw [mul_comm,← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have sq : 4*s+8 ≤ s^2/2 := by
    have : 8*s+16 ≤ s^2 := by nlinarith
    omega
  have upper : A ≤ 2^(j/2) := by
    calc
      A ≤ 2*2^s*(8*2^s) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (ll.trans Nat.lt_two_pow_self.le))
        ((Nat.div_le_self _ _).trans hi)
      _ = 2^(2*s+4) := by rw [pow_add,mul_comm 2 s,pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have lower : 2^s*s ≤ A*d := by
    change 2^s*s ≤ 2*2^l*(slope z.2/d)*d
    rw [mul_assoc,Nat.div_mul_cancel dv,mul_comm (2^s)]
    exact Nat.mul_le_mul lh lo
  have enough : (2^(j/64) : ℕ)^32 ≤ 2^j/A := by
    apply (Nat.le_div_iff_mul_le ap).mpr
    apply le_trans (Nat.mul_le_mul_left _ upper)
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have one : 1 ≤ 2^j/A := le_trans (by positivity : 0 < (2^(j/64) : ℕ)^32) enough
  refine ⟨enough.trans (Nat.le_succ _),?_⟩
  calc
    (2^j/A+1)*(2^s*s) ≤ (2*(2^j/A))*(A*d) := Nat.mul_le_mul (by omega) lower
    _ = 2*((2^j/A)*A)*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

end Young.Sieve
