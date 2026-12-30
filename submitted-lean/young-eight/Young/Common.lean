import Young.Triples

namespace Young
namespace Triple

variable {t s t2 s2 : Triple} {l : ℕ}

theorem Valid.oddL {Δ : ℕ} (h : t.Valid Δ) : Odd t.L :=
  h.ou.add_even (even_two_mul _)

theorem Valid.residueInt {Δ : ℕ} (h : t.Valid Δ) :
    ((2*Δ : ℕ) : ℤ) ∣ (t.value : ℤ) - t.u := by
  have e := h.sideEq
  have d := Int.natCast_dvd_natCast.mpr h.residue
  rw [show (t.value : ℤ) - t.u = t.side by omega]
  exact d

theorem twoPowCoprime {n : ℕ} (hn : Odd n) : Nat.Coprime (2*2^l) n := by
  rw [← pow_succ']
  exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hn)

theorem Valid.common_v (ht : t.Valid (2^l)) (_hs : s.Valid (2^l))
    (eq : t.value = s.value) : t.v ≡ s.v [MOD Nat.gcd t.L s.L] := by
  rw [Nat.modEq_iff_dvd]
  have co : IsCoprime ((Nat.gcd t.L s.L : ℕ) : ℤ) ((2 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_two_right.mpr (ht.oddL.of_dvd_nat (Nat.gcd_dvd_left _ _))))
  apply co.dvd_of_dvd_mul_left
  have e : ((2 : ℕ) : ℤ) * ((s.v : ℤ) - t.v) =
      (t.q : ℤ) * t.L - (s.q : ℤ) * s.L := by
    have := congrArg (fun n : ℕ => (n : ℤ)) eq
    simp only [value] at this
    push_cast at this ⊢
    linarith
  rw [e]
  exact dvd_sub
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)

/-- Two collisions with the same parameters `u, v, u', v'` have values in one class
modulo `2 * 2^l * lcm L L'`. -/
theorem Valid.collisionClass (ht : t.Valid (2^l)) (hs : s.Valid (2^l)) (ht2 : t2.Valid (2^l))
    {n n2 : ℕ} (hn : t.value = n) (hsn : s.value = n)
    (hn2 : t2.value = n2) (hsn2 : s2.value = n2)
    (hu : t.u = t2.u) (hv : t.v = t2.v) (hu' : s.u = s2.u) (hv' : s.v = s2.v) :
    n ≡ n2 [MOD 2*2^l*Nat.lcm t.L s.L] := by
  rw [Nat.modEq_iff_dvd]
  have hL : t2.L = t.L := by simp only [L, hu, hv]
  have hL' : s2.L = s.L := by simp only [L, hu', hv']
  have mod (a b : Triple) (na nb : ℕ) (ha : a.value = na) (hb : b.value = nb)
      (u : a.u = b.u) (v : a.v = b.v) : (a.L : ℤ) ∣ (nb : ℤ) - na := by
    subst ha hb
    have l : b.L = a.L := by simp only [L, u, v]
    simp only [value, l, v]
    push_cast
    exact ⟨b.q - a.q, by ring⟩
  have d1 := mod t t2 n n2 hn hn2 hu hv
  have d2 := mod s s2 n n2 hsn hsn2 hu' hv'
  have dl : ((Nat.lcm t.L s.L : ℕ) : ℤ) ∣ (n2 : ℤ) - n := by
    rw [Int.natCast_dvd] at d1 d2 ⊢
    exact Nat.lcm_dvd (by simpa using d1) (by simpa using d2)
  have d0 : ((2*2^l : ℕ) : ℤ) ∣ (n2 : ℤ) - n := by
    have a := ht.residueInt
    have b := ht2.residueInt
    rw [hn] at a
    rw [hn2, ← hu] at b
    have := dvd_sub b a
    rw [show (n2 : ℤ) - t.u - (n - t.u) = (n2 : ℤ) - n by ring] at this
    exact this
  have co : IsCoprime ((2*2^l : ℕ) : ℤ) ((Nat.lcm t.L s.L : ℕ) : ℤ) := by
    apply Nat.isCoprime_iff_coprime.mpr
    exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      (twoPowCoprime (ht.oddL.mul hs.oddL))
  have := co.mul_dvd d0 dl
  exact_mod_cast this

end Triple
end Young
