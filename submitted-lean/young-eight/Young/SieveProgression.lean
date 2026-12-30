import Young.CollisionSieve

open Finset
namespace Young.Sieve

theorem progression_step {A B M a b c d : ℕ} (ap : 0 < A) (bp : 0 < B)
    (cop : M.Coprime B) (le : a ≤ c) (mod : a ≡ c [MOD M])
    (eq : c*A + b*B = a*A + d*B) :
    ∃ t : ℕ, c = a + M*(B/A.gcd B)*t ∧ d = b + M*(A/A.gcd B)*t := by
  let h := A.gcd B
  have hp : 0 < h := Nat.gcd_pos_of_pos_left _ ap
  have da : A/h*h = A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have db : B/h*h = B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have diff : (c-a)*(A/h)+b*(B/h) = d*(B/h) := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [Nat.add_mul,mul_assoc,mul_assoc,mul_assoc,da,db,Nat.sub_mul]
    have := Nat.mul_le_mul_right A le
    omega
  have dv : B/h ∣ (c-a)*(A/h) :=
    (Nat.dvd_add_iff_left (dvd_mul_left (B/h) b)).mpr (diff ▸ dvd_mul_left _ _)
  have reduced := (Nat.coprime_div_gcd_div_gcd hp).symm.dvd_of_dvd_mul_right dv
  have both := (cop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right A B))).mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' le).mp mod) reduced
  obtain ⟨t,ht⟩ := both
  change c-a = M*(B/h)*t at ht
  refine ⟨t,by change c = a + M*(B/h)*t; omega,?_⟩
  rw [ht] at diff
  have pos : 0 < B/h := Nat.pos_of_mul_pos_right (show 0 < B/h*h by rw [db]; exact bp)
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [← diff]
  unfold h
  ring

theorem primePairs_step {Y Q l a b c d : ℕ} {z : Pair} (hz : z ∈ admissible Y l)
    (x : (a,b) ∈ primePairs Q l z) (y : (c,d) ∈ primePairs Q l z) (le : a ≤ c) :
    ∃ t : ℕ, c = a + (2*2^l)*(slope z.2 / commonDivisor z)*t ∧
      d = b + (2*2^l)*(slope z.1 / commonDivisor z)*t := by
  obtain ⟨left,right⟩ := mem_product.mp (mem_filter.mp hz).1
  have odd {p : ℕ × ℕ} (h : p ∈ small Y) : Odd (slope p) :=
    (mem_filter.mp h).2.1.add_even (even_two_mul _)
  obtain ⟨ab,e⟩ := mem_filter.mp x
  obtain ⟨cd,f⟩ := mem_filter.mp y
  have ma := (mem_filter.mp (mem_product.mp ab).1).2.2
  have mc := (mem_filter.mp (mem_product.mp cd).1).2.2
  apply progression_step (odd left).pos (odd right).pos (Triple.twoPowCoprime (odd right)) le
  · exact Nat.ModEq.cancel_right_of_coprime (Triple.twoPowCoprime (odd left)).gcd_eq_one
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (ma.trans mc.symm))
  · simp only at e f
    omega

end Young.Sieve
