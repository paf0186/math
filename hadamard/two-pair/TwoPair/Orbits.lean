module

public import TwoPair.Fourier

/-!
# Invariant binary labels on a cyclic group

Sites are the nonzero orbits under the multiplier subgroup and negation.
There is one independent bit per site. Nothing in the orbit construction
requires a free action or a prime modulus.
-/

@[expose] public section

noncomputable section
namespace TwoPair.Bin.Spectrum

open scoped Classical
open Finset

variable {m : ℕ} (K : Subgroup (ZMod m)ˣ)

/-- Adjoin the reversal multiplier. -/
def signed : Subgroup (ZMod m)ˣ where
  carrier := {t | t ∈ K ∨ -t ∈ K}
  one_mem' := Or.inl K.one_mem
  mul_mem' := by
    rintro x y (hx|hx) (hy|hy)
    · exact Or.inl (K.mul_mem hx hy)
    · exact Or.inr (by simpa using K.mul_mem hx hy)
    · exact Or.inr (by simpa using K.mul_mem hx hy)
    · exact Or.inl (by simpa using K.mul_mem hx hy)
  inv_mem' := by
    rintro x (hx|hx)
    · exact Or.inl (K.inv_mem hx)
    · exact Or.inr (by simpa using K.inv_mem hx)

def mult : Setoid (ZMod m) where
  r x y := ∃ t : K, t.val.val * x = y
  iseqv := by
    refine ⟨fun x => ⟨1,by simp⟩,?_,?_⟩
    · rintro x y ⟨t,rfl⟩
      exact ⟨t⁻¹,t.val.inv_mul_cancel_left _⟩
    · rintro x y z ⟨t,rfl⟩ ⟨u,rfl⟩
      exact ⟨u*t,mul_assoc _ _ _⟩

abbrev Nonzero (m : ℕ) := {x : ZMod m // x ≠ 0}
abbrev relation := (mult (signed K)).comap (Subtype.val : Nonzero m → ZMod m)
def Site := Quotient (relation K)
instance [NeZero m] : Fintype (Site K) := by unfold Site; exact Fintype.ofFinite _
def site (x : Nonzero m) : Site K := Quotient.mk _ x
def point (i : Site K) : Nonzero m := Quotient.out i

theorem point_eq (i : Site K) : site K (point K i) = i := Quotient.out_eq i
theorem site_iff {x y : Nonzero m} :
    site K x = site K y ↔ ∃ t : signed K, t.val.val * x.val = y.val := Quotient.eq

def Fixed (f : ZMod m → Bit) : Prop := ∀ t : K, ∀ x, f (t.val.val*x) = f x

variable {K} {f g : ZMod m → Bit}

theorem Fixed.add (hf : Fixed K f) (hg : Fixed K g) : Fixed K (f+g) :=
  fun t x => by simp [hf t,hg t]

theorem Fixed.mul (hf : Fixed K f) (hg : Fixed K g) : Fixed K (f*g) :=
  fun t x => by simp [hf t,hg t]

theorem Fixed.rev (hf : Fixed K f) : Fixed K (Bin.rev f) :=
  fun t x => by simp [Bin.rev,← mul_neg,hf t]

theorem Fixed.convolve [NeZero m] (hf : Fixed K f) (hg : Fixed K g) : Fixed K (conv f g) := by
  intro t x
  symm
  apply Fintype.sum_equiv t.val.mulLeft
  intro y
  rw [Units.mulLeft_apply,← mul_sub,hf t,hg t]

theorem Fixed.signed (hf : Fixed K f) (h : Label f) : Fixed (Spectrum.signed K) f := by
  rintro ⟨t,ht⟩ x
  rcases ht with ht|ht
  · exact hf ⟨t,ht⟩ x
  · have e := hf ⟨-t,ht⟩ x
    change f ((-t).val*x) = f x at e
    simpa [h.symm] using e

theorem fixed_E (K : Subgroup (ZMod m)ˣ) : Fixed K E :=
  fun t x => by simp [E,Units.mul_right_eq_zero]

variable (K)

/-- Symmetric normalized labels invariant under the original multipliers. -/
abbrev R := {f : ZMod m → Bit // Label f ∧ Fixed K f}

def expand (w : Site K → Bit) (x : ZMod m) : Bit :=
  if h : x=0 then 0 else w (site K ⟨x,h⟩)

theorem expand_fixed (w : Site K → Bit) : Fixed (signed K) (expand K w) := by
  intro t x
  by_cases hx : x = 0
  · simp [hx]
  have ht : t.val.val*x ≠ 0 := mt t.val.mul_right_eq_zero.mp hx
  rw [expand,dite_eq_right ht,expand,dite_eq_right hx]
  exact congrArg w ((site_iff K).mpr ⟨t,rfl⟩).symm

def inflate (w : Site K → Bit) : R K := by
  refine ⟨expand K w, ⟨by simp [expand],?_⟩,?_⟩
  · intro x
    simpa using expand_fixed K w ⟨-1,Or.inr (by simp)⟩ x
  · exact fun t x => expand_fixed K w ⟨t.val,Or.inl t.property⟩ x

theorem on_site (f : ZMod m → Bit) (hf : Fixed (signed K) f) (x : Nonzero m) :
    f (point K (site K x)).val = f x.val := by
  obtain ⟨t,ht⟩ := (site_iff K).mp (point_eq K (site K x))
  rw [← ht,hf t]

def siteEquiv : (Site K → Bit) ≃ R K where
  toFun := inflate K
  invFun f i := f.val (point K i).val
  left_inv w := by
    funext i
    change expand K w _ = _
    rw [expand,dite_eq_right (point K i).property,point_eq]
  right_inv f := by
    apply Subtype.ext
    funext x
    change expand K (fun i => f.val (point K i).val) x = f.val x
    by_cases hx : x=0
    · simp [hx,expand,f.property.1.zero]
    rw [expand,dite_eq_right hx]
    exact on_site K f.val (f.property.2.signed f.property.1) ⟨x,hx⟩

theorem size_R [NeZero m] : Fintype.card (R K) = 2 ^ Fintype.card (Site K) := by
  rw [← Fintype.card_congr (siteEquiv K),Fintype.card_fun,ZMod.card]

end TwoPair.Bin.Spectrum
