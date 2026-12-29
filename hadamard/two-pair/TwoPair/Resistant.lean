module

public import TwoPair.TwentyFive
public import TwoPair.RotationProfiles

/-!
# An infinite family with no alignable triple

The two pairs are genuinely necessary for these particular words, even
if every word is translated independently. Nothing is asserted about other
quadruples on the same group.
-/

@[expose] public section

namespace TwoPair.Sparse

def Resistant (n : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
    (f : Fin 4 → G → ℤ), Split f ∧ Robust f ∧ Fintype.card G = n

theorem Resistant.step {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {f : Fin 4 → G → ℤ} {n : ℕ} (s : Resistant n)
    (ho : Odd (Fintype.card G)) (hf : Flat f) : Resistant (Fintype.card G * n) := by
  obtain ⟨H,_,_,_,g,hg,hr,rfl⟩ := s
  exact ⟨G × H,inferInstance,inferInstance,inferInstance,join f g,hf.mul hg,
    hr.mul ho hf hg.enc,Fintype.card_prod G H⟩

theorem Resistant.fourth {n : ℕ} (s : Resistant n) {a : ℕ} (ha : Odd a) :
    Resistant (a^4*n) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h₁ : a=1
    · simpa [h₁] using s
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
    have he : p * (a/p) = a := Nat.mul_div_cancel' hd
    have ⟨hop,hoq⟩ := Nat.odd_mul.mp (show Odd (p*(a/p)) from he.symm ▸ ha)
    obtain ⟨G,_,_,_,f,hf,hc⟩ := Directions.flat_prime hp hop
    have hu := (ih _ (Nat.div_lt_self ha.pos hp.one_lt) hoq).step (by rw [hc]; exact hop.pow) hf
    rw [hc, ← mul_assoc,← mul_pow,he] at hu
    exact hu

theorem resistant_tower (j : ℕ) : Resistant (9^j*25) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨ZMod 25,inferInstance,inferInstance,inferInstance,seed,seed_split,
      seed_robust,ZMod.card _⟩
  | succ j ih =>
    have e : Fintype.card Plane = 9 := by rw [Fintype.card_prod,ZMod.card]
    rw [pow_succ',mul_assoc,← e]
    exact ih.step (by rw [e]; decide) nine_flat

theorem resistant_fourth {a : ℕ} (ha : Odd a) (j : ℕ) :
    Resistant (a^4*(9^j*25)) :=
  (resistant_tower j).fourth ha

def SeparatedInput (n : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (f : Fin 4 → G → ℤ),
    Fintype.card G = n ∧ Hyp 0 f ∧ Separated f

theorem Resistant.paired {n : ℕ} (s : Resistant n) : SeparatedInput n := by
  obtain ⟨G,_,_,_,f,hf,hr,rfl⟩ := s
  exact ⟨G,inferInstance,inferInstance,words f,rfl,hf.paired,hr.separated hf.enc⟩

theorem Resistant.extend {G : Type} [AddCommGroup G] [Fintype G]
    {f : Fin 4 → G → ℤ} {h : G} {n : ℕ} (s : Resistant n)
    (ho : Odd (Fintype.card G)) (hf : Hyp h f) (hc : CommonCut f) :
    SeparatedInput (Fintype.card G * n) := by
  obtain ⟨H,_,_,_,g,hg,hr,rfl⟩ := s
  obtain ⟨z,rfl⟩ := centre_exists ho h
  have hu := hf.normalize
  have hu' : CommonCut (normalize z f) := by
    apply (common_iff_four hu.sign).mpr
    intro x
    have e := (common_iff_four hf.sign).mp hc
    rw [normalize_four,e,e,one_mul]
  exact ⟨G × H, inferInstance,inferInstance,Sparse.extend (normalize z f) g,
    Fintype.card_prod G H, extend_paired hu hu' hg,
    extend_separated ho hu hu' (normalize_origin hf.sign _) hg hr⟩

theorem resistant_with_power {a : ℕ} (ha : Odd a) (j k : ℕ) :
    SeparatedInput ((2^(k+1)+1) * (a^4*(9^j*25))) := by
  obtain ⟨h,f,hf,hc⟩ := power_input (k+1)
  have ho : Odd (Fintype.card (ZMod (2^(k+1)+1))) := by
    rw [ZMod.card,pow_succ']
    exact ⟨_,rfl⟩
  simpa only [ZMod.card] using (resistant_fourth ha j).extend ho hf hc

theorem SeparatedInput.finish {n : ℕ} (s : SeparatedInput n) (l : ℕ) :
    HasHadamard (4 * (n*(2^l+1))) := by
  obtain ⟨_,_,_,_,rfl,hf,_⟩ := s
  exact multiply_power hf l

end TwoPair.Sparse
