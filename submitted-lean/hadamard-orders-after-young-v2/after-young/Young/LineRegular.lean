import Young.SieveLine

open Finset
namespace Young.Sieve

def exceptionProduct (z : Pair) :=
  slope z.1 * slope z.2 * (z.1.2-z.2.2 + (z.2.2-z.1.2))

theorem exceptionProduct_pos {Y l : ℕ} {z : Pair} (hz : z ∈ admissible Y l) :
    0 < exceptionProduct z := by
  obtain ⟨h,ne,_⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have pa : 0 < slope z.1 := ((mem_filter.mp ha).2.1.add_even (even_two_mul _)).pos
  have pb : 0 < slope z.2 := ((mem_filter.mp hb).2.1.add_even (even_two_mul _)).pos
  exact Nat.mul_pos (Nat.mul_pos pa pb) (by omega)

theorem line_regular {Q l a b p : ℕ} {z : Pair} (ab : (a,b) ∈ primePairs Q l z)
    (pr : p.Prime) (big : 5 ≤ p) (nd : ¬p ∣ exceptionProduct z) :
    ¬p ∣ step l z ∧ ¬p ∣ step l z.swap ∧ ¬ (step l z*b ≡ step l z.swap*a [MOD p]) := by
  have two : ¬p ∣ 2 := fun dv => by
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  have cop := pr.coprime_iff_not_dvd.mpr two
  have evenPow := cop.mul_right (cop.pow_right l)
  have ha : ¬p ∣ slope z.1 := fun h => nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hb : ¬p ∣ slope z.2 := fun h => nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have dv1 : commonDivisor z ∣ slope z.1 := Nat.gcd_dvd_left _ _
  have dv2 : commonDivisor z ∣ slope z.2 := Nat.gcd_dvd_right _ _
  rw [show step l z.swap = 2*2^l*(slope z.1/commonDivisor z) by
    simp [step,commonDivisor,Nat.gcd_comm],step]
  refine ⟨fun h => hb ((evenPow.dvd_of_dvd_mul_left h).trans (Nat.div_dvd_of_dvd dv2)),
    fun h => ha ((evenPow.dvd_of_dvd_mul_left h).trans (Nat.div_dvd_of_dvd dv1)),?_⟩
  intro congr
  rw [mul_assoc (2*2^l),mul_assoc (2*2^l)] at congr
  have rel := (Nat.ModEq.cancel_left_of_coprime evenPow.gcd_eq_one congr).mul_left (commonDivisor z)
  rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' dv1,Nat.mul_div_cancel' dv2,
    mul_comm _ b,mul_comm _ a] at rel
  have eq : a*slope z.1 + 2*z.1.2 = b*slope z.2 + 2*z.2.2 := (mem_filter.mp ab).2
  have diff := Nat.ModEq.add_left_cancel rel.symm (show
    a*slope z.1 + 2*z.1.2 ≡ b*slope z.2 + 2*z.2.2 [MOD p] from by rw [eq])
  have m := Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one diff
  apply nd
  unfold exceptionProduct
  apply dvd_mul_of_dvd_right
  rcases le_total z.1.2 z.2.2 with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact (Nat.modEq_iff_dvd' h).mp m
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact (Nat.modEq_iff_dvd' h).mp m.symm

end Young.Sieve
