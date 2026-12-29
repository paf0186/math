module

public import TwoPair.Components
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Binary evaluation on a cyclic group

We use a primitive additive character into a field of characteristic
two. Distinctness of its translates gives inversion even for composite
moduli, and Frobenius acts on the argument by doubling.
-/

@[expose] public section

noncomputable section
namespace TwoPair.Bin.Spectrum

open Finset

variable {m : ℕ} [NeZero m] {F : Type} [Field F] [CharP F 2]

def liftBit (F : Type) [Field F] [CharP F 2] : Bit →+* F :=
  ZMod.castHom (dvd_refl 2) F

omit [NeZero m] in
theorem cast_odd (ho : Odd m) : (m : F) = 1 := by
  obtain ⟨n,hn⟩ := ho
  rw [hn,Nat.cast_add,Nat.cast_mul,Nat.cast_one,CharP.cast_eq_zero,zero_mul,zero_add]

omit [NeZero m] in
theorem character (ho : Odd m) :
    ∃ (L : Type) (_ : Field L) (_ : CharP L 2) (χ : AddChar (ZMod m) L), χ.IsPrimitive := by
  let t : ℕ+ := ⟨m,ho.pos⟩
  have hn : (t : Bit) ≠ 0 := by change (m:Bit) ≠ 0; rw [cast_odd ho]; decide
  let c := AddChar.primitiveZModChar t Bit hn
  let L := CyclotomicField c.n Bit
  exact ⟨L,inferInstance,charP_of_injective_ringHom (algebraMap Bit L).injective 2,c.char,c.prim⟩

variable (χ : AddChar (ZMod m) F)

def ft (f : ZMod m → Bit) (a : ZMod m) := ∑ x, liftBit F (f x) * χ (a*x)

theorem ft_add (f g : ZMod m → Bit) (a : ZMod m) :
    ft χ (f+g) a = ft χ f a + ft χ g a := by
  simp [ft,add_mul,sum_add_distrib]

theorem ft_mul (f g : ZMod m → Bit) (a : ZMod m) :
    ft χ (conv f g) a = ft χ f a * ft χ g a := by
  simp only [ft,conv,map_sum,map_mul,sum_mul]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro x
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight x)
  intro y
  rw [Equiv.subRight_apply,← show a*x+a*(y-x)=a*y by ring,χ.map_add_eq_mul]
  ring

theorem ft_zero (ho : Odd m) {f : ZMod m → Bit} (hf : Label f) : ft χ f 0 = 0 := by
  have hs := hf.sum (by rwa [ZMod.card])
  simp [ft,← map_sum,hs]

theorem ft_unit (hc : χ.IsPrimitive) {a : ZMod m} (ha : a ≠ 0) :
    ft χ E a = 1 := by
  have h : ∑ x, χ (a*x) = 0 := by
    simpa [mul_comm a,ha] using AddChar.sum_mulShift a hc
  have e (x : ZMod m) : liftBit F (E x) * χ (a*x) =
      χ (a*x) + (if x=0 then 1 else 0) := by
    by_cases hx : x=0
    · simp [hx,E,← two_mul,CharTwo.two_eq_zero]
    · simp [hx,E]
  simp [ft,e,sum_add_distrib,h]

theorem orthogonal (ho : Odd m) (hc : χ.IsPrimitive) (f : ZMod m → Bit) (x : ZMod m) :
    ∑ a, ft χ f a * χ (a*(-x)) = liftBit F (f x) := by
  simp only [ft,sum_mul,mul_assoc,← χ.map_add_eq_mul,← mul_add]
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_mulShift _ hc,ZMod.card,add_neg_eq_zero,Nat.cast_ite,
    cast_odd ho,Nat.cast_zero,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem ft_injective (ho : Odd m) (hc : χ.IsPrimitive) : Function.Injective (ft χ) := by
  intro f g he
  ext x
  apply (liftBit F).injective
  rw [← orthogonal χ ho hc f,← orthogonal χ ho hc g,he]

theorem ft_square (f : ZMod m → Bit) (a : ZMod m) : ft χ f (a+a) = (ft χ f a)^2 := by
  rw [← frobenius_def]
  have e (b : Bit) : frobenius F 2 (liftBit F b) = liftBit F b := by
    rw [← RingHom.map_frobenius,frobenius_def]
    have hb : b^2 = b := by revert b; decide
    rw [hb]
  simp only [ft,map_sum,map_mul,e,frobenius_def,pow_two,← χ.map_add_eq_mul,add_mul]

theorem ft_invariant {f : ZMod m → Bit} {t : (ZMod m)ˣ}
    (hf : ∀ x, f (t.val*x) = f x) (a : ZMod m) : ft χ f (t.val*a) = ft χ f a := by
  apply Fintype.sum_equiv t.mulLeft
  intro x
  change _ = liftBit F (f (t.val*x)) * χ (a*(t.val*x))
  rw [hf,show a*(t.val*x) = t.val*a*x by ring]

end TwoPair.Bin.Spectrum
