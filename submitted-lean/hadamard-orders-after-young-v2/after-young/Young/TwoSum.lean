import Young.TwoDefs

open Finset
open scoped Classical
namespace Young.Explicit.Two

theorem geom_two_lt (n : ℕ) : ∑ i ∈ range n, 2^i < 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

theorem pow11_le {s v : ℕ} (h : 9*s ≤ 10*v) : s^11 ≤ 4*v^11 := by
  have h1 : (9*s)^11 ≤ (10*v)^11 := Nat.pow_le_pow_left h 11
  have h2 : (10:ℕ)^11 ≤ 4*9^11 := by norm_num
  rw [mul_pow, mul_pow] at h1
  have h3 : 9^11*s^11 ≤ 9^11*(4*v^11) := by
    calc 9^11*s^11 ≤ 10^11*v^11 := h1
      _ ≤ (4*9^11)*v^11 := Nat.mul_le_mul_right _ h2
      _ = 9^11*(4*v^11) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

theorem bad_sum_at {w : ℕ} (few : FewAt w) {s : ℕ} (lo : 100000 ≤ s) (hi : s ≤ Balanced.cap) :
    32*2^(s/16)*(∑ v ∈ Finset.Icc ((9*s+9)/10) (s-s/16-4), (badAt w v).card)*s^11
      ≤ 2^9*2^s := by
  set b := s - s/16 - 4 with hb
  have hterm : ∀ v ∈ Finset.Icc ((9*s+9)/10) b, (badAt w v).card*s^11 ≤ 4*2^v := by
    intro v hv
    rw [Finset.mem_Icc] at hv
    have h9 : 9*s ≤ 10*v := by omega
    have hv1 : 1 ≤ v := by omega
    have hvc : v ≤ Balanced.cap := by omega
    calc (badAt w v).card*s^11 ≤ (badAt w v).card*(4*v^11) :=
          Nat.mul_le_mul_left _ (pow11_le h9)
      _ = 4*((badAt w v).card*v^11) := by ring
      _ ≤ 4*2^v := Nat.mul_le_mul_left _ (few v hv1 hvc)
  have hsum : (∑ v ∈ Finset.Icc ((9*s+9)/10) b, (badAt w v).card)*s^11 ≤ 4*2^(b+1) := by
    rw [Finset.sum_mul]
    calc ∑ v ∈ Finset.Icc ((9*s+9)/10) b, (badAt w v).card*s^11
        ≤ ∑ v ∈ Finset.Icc ((9*s+9)/10) b, 4*2^v := Finset.sum_le_sum hterm
      _ ≤ ∑ v ∈ range (b+1), 4*2^v := by
          apply Finset.sum_le_sum_of_subset
          intro x hx
          rw [Finset.mem_Icc] at hx
          rw [Finset.mem_range]; omega
      _ = 4*∑ v ∈ range (b+1), 2^v := by rw [Finset.mul_sum]
      _ ≤ 4*2^(b+1) := Nat.mul_le_mul_left _ (geom_two_lt _).le
  have hexp : s/16 + (b+1) + 7 ≤ s + 9 := by omega
  calc 32*2^(s/16)*(∑ v ∈ Finset.Icc ((9*s+9)/10) b, (badAt w v).card)*s^11
      = 32*2^(s/16)*((∑ v ∈ Finset.Icc ((9*s+9)/10) b, (badAt w v).card)*s^11) := by ring
    _ ≤ 32*2^(s/16)*(4*2^(b+1)) := Nat.mul_le_mul_left _ hsum
    _ = 2^(s/16 + (b+1) + 7) := by rw [pow_add, pow_add]; ring
    _ ≤ 2^(s+9) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = 2^9*2^s := by rw [pow_add]; ring

theorem bad_sum (few : Few) {s : ℕ} (lo : 100000 ≤ s) (hi : s ≤ Balanced.cap) :
    32*2^(s/16)*(∑ v ∈ Finset.Icc ((9*s+9)/10) (s-s/16-4), (bad v).card)*s^11
      ≤ 2^9*2^s := by
  exact bad_sum_at (w := 1839) few lo hi

end Young.Explicit.Two
