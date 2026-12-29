module

public import TwoPair.Counting

/-!
# Orienting pairs of multiplier orbits

For an odd-order multiplier subgroup, nonzero directed orbits come in
disjoint pairs exchanged by negation. Comparing indices chooses a selector.
-/

@[expose] public section

noncomputable section
namespace TwoPair.Bin.Spectrum

open scoped Classical

variable {m : ℕ} [NeZero m] (K : Subgroup (ZMod m)ˣ) (ho : Odd m)
  (hk : Odd (Fintype.card K))

include ho hk in
theorem no_opposite (x : ZMod m) (hx : x ≠ 0) (u : K) : u.val.val*x ≠ -x := by
  intro h
  have step (n : ℕ) : (u^n).val.val*x = (-1)^n*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Subgroup.coe_mul,Units.val_mul,mul_assoc,h,mul_neg,ih,pow_succ]
      ring
  have e := step (Fintype.card K)
  rw [pow_card_eq_one,hk.neg_one_pow,neg_one_mul] at e
  apply hx
  exact no_fixed (odd_card ho) (by simpa using e.symm)

include ho hk in
theorem selector : ∃ c : ZMod m → Bit, Orientation c ∧ Fixed K c := by
  let : Fintype (Quotient (mult K)) := Fintype.ofFinite _
  let e := Fintype.equivFin (Quotient (mult K))
  let index (x : ZMod m) := e (Quotient.mk (mult K) x)
  have inv (u : K) (x : ZMod m) : index (u.val.val*x) = index x := by
    symm
    exact congrArg e (Quotient.sound (s:=mult K) ⟨u,rfl⟩)
  refine ⟨fun x => if index x < index (-x) then 1 else 0, ⟨by simp,?_⟩,?_⟩
  · intro x hx
    have he : index x ≠ index (-x) := by
      intro h
      obtain ⟨u,hu⟩ := Quotient.exact (e.injective h)
      exact no_opposite K ho hk x hx u hu
    simp only [neg_neg]
    rcases lt_or_gt_of_ne he with hlt|hlt
    · simp [hlt,not_lt.mpr hlt.le]
    · simp [hlt, not_lt.mpr hlt.le]
  · intro t x
    simp only [← mul_neg,inv]

omit [NeZero m] in
theorem fixed_build {c a b s t u v : ZMod m → Bit}
    (hc : Fixed K c) (ha : Fixed K a) (hb : Fixed K b) (hs : Fixed K s) (ht : Fixed K t)
    (hu : Fixed K u) (hv : Fixed K v) (i : Fin 4) : Fixed K (build c a b s t u v i) := by
  have he := hu.add (hc.mul ha)
  have hf := hv.add (hc.mul hb)
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact he
  · exact he.add hs
  · exact hf
  · exact hf.add ht

end TwoPair.Bin.Spectrum
