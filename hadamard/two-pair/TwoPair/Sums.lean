module

public import TwoPair.Normalize
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Row sums and a multiplier obstruction

The weight difference for a pair of matched words is even. Under a common
free action away from zero the difference is also divisible by the order
of the acting group. The order need only be odd, with no primality condition.
-/

@[expose] public section

namespace TwoPair

open Finset Bin
variable {G : Type} [AddCommGroup G] [Fintype G]

def sums (f : Fin 4 → G → ℤ) (i : Fin 4) := ∑ x, f i x
def norm4 (s : Fin 4 → ℤ) := ∑ i, s i * s i

theorem sum_corr (a b : G → ℤ) : ∑ d, corr a b d = (∑ x, a x) * (∑ y, b y) := by
  simp only [corr]
  rw [sum_comm,sum_mul]
  apply Fintype.sum_congr
  intro x
  rw [← mul_sum]
  exact congrArg (a x * ·) (Equiv.sum_comp (Equiv.addLeft x) b)

theorem sum_total (f : Fin 4 → G → ℤ) : ∑ d, total f d = norm4 (sums f) := by
  simp only [total,norm4,sums]
  rw [sum_comm]
  exact Fintype.sum_congr _ _ fun i => sum_corr _ _

variable {f : Fin 4 → G → ℤ}

theorem Complementary.norm (hf : Complementary f) :
    norm4 (sums f) = 4 * (Fintype.card G : ℤ) := by
  rw [← sum_total,sum_eq_single (0 : G), hf.sign.total_zero]
  · exact fun d _ hd => hf.zero _ hd
  · simp

omit [AddCommGroup G] in
theorem Signs.sums (hf : Signs f) (i : Fin 4) :
    TwoPair.sums f i = Fintype.card G - 2 * wt (bits f i) := by
  unfold TwoPair.sums
  conv_lhs => rw [← signs_bits hf]
  simp [signs,sgn,wt,sum_sub_distrib,mul_sum]

omit [AddCommGroup G] in
theorem Signs.parity (hf : Signs f) (i : Fin 4) :
    TwoPair.sums f i % 2 = (Fintype.card G : ℤ) % 2 := by rw [hf.sums i]; omega

/-- A hypothesis on the negative counts also usable with nonfree orbits. -/
def WeightsBy (d : ℕ) (f : Fin 4 → G → ℤ) : Prop :=
  ∀ i, (d : ℤ) ∣ wt (bits f i)

omit [Fintype G] [AddCommGroup G] in
theorem even_multiple {d : ℕ} (hd : Odd d) {x : ℤ} (h : (d : ℤ) ∣ x)
    (h₂ : (x : Bit) = 0) : (2*(d : ℤ)) ∣ x := by
  obtain ⟨y,rfl⟩ := h
  have hc : ((d : ℤ) : Bit) = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [Int.cast_natCast,hk,Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one,
      show (2:Bit) = 0 by decide,zero_mul,zero_add]
  rw [Int.cast_mul,hc,one_mul,ZMod.intCast_zmod_eq_zero_iff_dvd] at h₂
  obtain ⟨k,hk⟩ := h₂
  exact ⟨k, by rw [hk]; push_cast; ring⟩

/-- Equal reversal masks give a stronger congruence within a pair. -/
theorem sums_matched {d : ℕ} (ho : Odd (Fintype.card G)) (hd : Odd d) (hf : Signs f)
    (hz : ∀ i, f i 0 = 1) (hw : WeightsBy d f) {i j : Fin 4}
    (hm : ∀ x, mask 0 (f i) x = mask 0 (f j) x) :
    4*(d : ℤ) ∣ sums f i - sums f j := by
  have hc : Label (bits f i + bits f j) := by
    refine ⟨by simp [bits,hz], fun x => (masks_eq_iff _ _ _ x).mp ?_⟩
    rw [signs_bits hf]
    simpa [mask] using hm x
  have hp : ((wt (bits f j)-wt (bits f i) : ℤ) : Bit) = 0 := by
    rw [Int.cast_sub,sub_eq_zero]
    apply eq_of_add_zero
    simpa only [wt, Int.cast_sum,ival_cast,Pi.add_apply,sum_add_distrib,add_comm]
      using hc.sum ho
  obtain ⟨k,hk⟩ := even_multiple hd (dvd_sub (hw j) (hw i)) hp
  rw [hf.sums,hf.sums]
  refine ⟨k,?_⟩
  calc
    _ = 2*(wt (bits f j)-wt (bits f i)) := by ring
    _ = _ := by rw [hk]; ring

variable {K : Type} [Group K] [Fintype K] [MulAction K G]

/-- Summing any invariant function vanishing at the origin gives a multiple
of the multiplier order when the action is free elsewhere. -/
theorem orbit_sum (hfree : ∀ x : G, x ≠ 0 → Function.Injective (fun a : K => a • x))
    {w : G → ℤ} (hz : w 0 = 0) (hw : ∀ (a : K) x, w (a • x) = w x) :
    (Fintype.card K : ℤ) ∣ ∑ x, w x := by
  classical
  let Ω := MulAction.orbitRel.Quotient K G
  let : Fintype Ω := Fintype.ofFinite _
  let : ∀ x : G, Fintype (MulAction.orbit K x) := fun _ => Fintype.ofFinite _
  rw [← Equiv.sum_comp (MulAction.selfEquivSigmaOrbits K G).symm w, Fintype.sum_sigma]
  apply dvd_sum
  intro o _
  let x : G := Quotient.out o
  have hconst (y : MulAction.orbit K x) : w y.val = w x := by
    obtain ⟨a,ha⟩ := y.property
    exact (congrArg w ha.symm).trans (hw a x)
  change (Fintype.card K : ℤ) ∣ ∑ y : MulAction.orbit K x, w y.val
  simp only [hconst,sum_const,card_univ,nsmul_eq_mul]
  by_cases hx : x = 0
  · rw [hx,hz,mul_zero]; exact dvd_zero _
  have he : Fintype.card K = Fintype.card (MulAction.orbit K x) := by
    let e : K → MulAction.orbit K x := fun k => ⟨k • x,k,rfl⟩
    apply Fintype.card_congr (Equiv.ofBijective e ?_)
    refine ⟨fun k l h => hfree x hx (congrArg Subtype.val h), ?_⟩
    rintro ⟨y,k,rfl⟩
    exact ⟨k,rfl⟩
  rw [← he]
  exact dvd_mul_right _ _

theorem multiplier_weights (hz : ∀ i, f i 0 = 1)
    (hfree : ∀ x : G, x ≠ 0 → Function.Injective (fun a : K => a • x))
    (hinv : ∀ i (a : K) x, f i (a • x) = f i x) :
    WeightsBy (Fintype.card K) f := by
  intro i
  apply orbit_sum hfree (w := fun x => ival (bits f i x))
  · simp [bits,hz,ival]
  · simp [bits,hinv]

theorem multiplier_matched (ho : Odd (Fintype.card G)) (hd : Odd (Fintype.card K))
    (hf : Signs f) (hz : ∀ i, f i 0 = 1)
    (hfree : ∀ x : G, x ≠ 0 → Function.Injective (fun a : K => a • x))
    (hinv : ∀ i (a : K) x, f i (a • x) = f i x) {i j : Fin 4}
    (hm : ∀ x, mask 0 (f i) x = mask 0 (f j) x) :
    4*(Fintype.card K : ℤ) ∣ sums f i - sums f j :=
  sums_matched ho hd hf hz (multiplier_weights hz hfree hinv) hm

end TwoPair
