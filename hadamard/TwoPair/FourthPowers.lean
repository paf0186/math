module

public import TwoPair.Eigen
public import TwoPair.Products

/-!
# Arbitrary odd fourth powers

At each prime factor we use a plane over its quadratic extension. The
factors may repeat. No primality restriction on the resulting length or
coprimality between input lengths is required.
-/

@[expose] public section

namespace TwoPair.Sparse

/-- Any strict split input stays strict through multiplication by the
fourth power of an arbitrary positive odd integer. -/
theorem Supply.fourth {n : ℕ} (h : Supply n) {a : ℕ} (ha : Odd a) : Supply (a^4*n) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h₁ : a=1
    · simpa [h₁] using h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have he : p * (a/p) = a := Nat.mul_div_cancel' hd
    have ho : Odd (p*(a/p)) := he.symm ▸ ha
    obtain ⟨G,_,_,_,f,hf,hc⟩ := Directions.flat_prime hp (Nat.odd_mul.mp ho).1
    have hu := (ih _ (Nat.div_lt_self ha.pos hp.one_lt) (Nat.odd_mul.mp ho).2).step hf
    rw [hc, ← mul_assoc,← mul_pow,he] at hu
    exact hu

theorem fourth_tower {a : ℕ} (ha : Odd a) (j : ℕ) : Supply (a^4*(9^j*5)) :=
  (tower j).fourth ha

/-- The decoded inputs have no common mask for any one shared reflection. -/
theorem Supply.strict_paired {n : ℕ} (h : Supply n) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (f : Fin 4 → G → ℤ),
      Fintype.card G = n ∧ Hyp 0 f ∧
        ∀ k, ¬ ∀ i x, mask k (f i) x = mask k (f 0) x := by
  obtain ⟨G,_,_,_,f,hf,hs,hc⟩ := h
  exact ⟨G,inferInstance,inferInstance,words f,hc,hf.paired,no_common hf.enc hs⟩

theorem paired_fourth {a : ℕ} (ha : Odd a) (j : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (f : Fin 4 → G → ℤ),
      Fintype.card G = a^4*(9^j*5) ∧ Hyp 0 f ∧
        ∀ k, ¬ ∀ i x, mask k (f i) x = mask k (f 0) x :=
  (fourth_tower ha j).strict_paired

theorem fourth_two_cuts {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    {h : G} {k : H} {u : Fin 4 → G → ℤ} {v : Fin 4 → H → ℤ}
    {a : ℕ} (ha : Odd a) (j : ℕ) (hu : Hyp h u) (cu : CommonCut u) (hv : Hyp k v)
    (cv : CommonCut v) :
    HasHadamard (4 * (Fintype.card G * (a^4*(9^j*5)) * Fintype.card H)) :=
  (fourth_tower ha j).two_cuts hu cu hv cv

theorem fourth_two_powers {a : ℕ} (ha : Odd a) (j k l : ℕ) :
    HasHadamard (4 * ((2^k+1) * (a^4*(9^j*5)) * (2^l+1))) := by
  obtain ⟨_,_,hu,cu⟩ := power_input k
  obtain ⟨_,_,hv,cv⟩ := power_input l
  simpa only [ZMod.card] using fourth_two_cuts ha j hu cu hv cv

end TwoPair.Sparse
