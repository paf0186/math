module

public import TwoPair.Doubling

/-!
# Counting prescribed pairs, including zero divisors

A pair of invariant labels is admissible if some linear combination
is the convolution identity. Test this in the independent field coordinates
indexed by the cycles of doubling.
-/

@[expose] public section

noncomputable section
namespace TwoPair.Bin.Spectrum

open scoped Classical
open Finset

variable {m : ℕ} [NeZero m] (K : Subgroup (ZMod m)ˣ) (ho : Odd m)

abbrev Row := R K × R K
def Good (x : Row K) : Prop :=
  ∃ y : Row K, lin x.1.val x.2.val y.1.val y.2.val = E
def Invertible (v : R K) : Prop := ∃ a : R K, conv v.val a.val = E
def zeroLabel : R K := ⟨0, ⟨rfl,fun _ => rfl⟩, fun _ _ => rfl⟩

theorem inv_iff (v : R K) : Invertible K v ↔ Good K (v,zeroLabel K) := by
  have hz (a : ZMod m → Bit) : conv 0 a = 0 := by rw [conv_comm,conv_zero]
  simp only [Invertible, Good, lin,zeroLabel,hz,add_zero]
  exact ⟨fun ⟨a,h⟩ => ⟨(a,a),h⟩,fun ⟨y,h⟩ => ⟨y.1,h⟩⟩

theorem good_of_inv (x : Row K) (h : Invertible K x.1 ∨ Invertible K x.2) : Good K x := by
  rcases h with ⟨a,ha⟩ | ⟨a,ha⟩
  · exact ⟨(a,zeroLabel K),by simp [lin,zeroLabel,ha]⟩
  · exact ⟨(zeroLabel K,a),by simp [lin,zeroLabel,ha]⟩

variable {F : Type} [Field F] [CharP F 2]
  (χ : AddChar (ZMod m) F) (hc : χ.IsPrimitive)

def pairEquiv : Row K ≃ ((i : Index K ho) → FieldAt K ho F i × FieldAt K ho F i) :=
  let e := coordEquiv K ho χ hc
  (e.prodCongr e).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm

theorem good_iff (x : Row K) :
    Good K x ↔ ∀ i, pairEquiv K ho χ hc x i ≠ 0 := by
  let e := coordEquiv K ho χ hc
  change Good K x ↔ ∀ i, (e x.1 i,e x.2 i) ≠ (0,0)
  constructor
  · rintro ⟨y,hy⟩ i h
    have H := (lin_iff K ho χ hc x.1 x.2 y.1 y.2).mp hy i
    have he : e x.1 i = 0 ∧ e x.2 i = 0 := Prod.mk.inj h
    change e x.1 i * e y.1 i + e x.2 i * e y.2 i = 1 at H
    simp [he] at H
  · intro h
    let a (i : Index K ho) : FieldAt K ho F i := (e x.1 i)⁻¹
    let b (i : Index K ho) : FieldAt K ho F i :=
      if e x.1 i = 0 then (e x.2 i)⁻¹ else 0
    refine ⟨(e.symm a,e.symm b),(lin_iff K ho χ hc x.1 x.2 _ _).mpr ?_⟩
    intro i
    change e x.1 i * e (e.symm a) i + e x.2 i * e (e.symm b) i = 1
    rw [e.apply_symm_apply,e.apply_symm_apply]
    by_cases hx : e x.1 i = 0
    · have ht : e x.2 i ≠ 0 := fun h' => h i (Prod.ext hx h')
      simp [a,b,hx,ht]
    · simp [a,b,hx]

theorem coord_zero (i : Index K ho) : coordEquiv K ho χ hc (zeroLabel K) i = 0 := by
  apply Subtype.ext
  change ft χ 0 (point K (Cycles.rep (double K ho) i)).val = 0
  simp [ft]

theorem invertible_iff (x : R K) :
    Invertible K x ↔ ∀ i, coordEquiv K ho χ hc x i ≠ 0 := by
  rw [inv_iff,good_iff K ho χ hc]
  change (∀ i, (coordEquiv K ho χ hc x i,coordEquiv K ho χ hc (zeroLabel K) i) ≠ (0,0)) ↔ _
  simp only [coord_zero,ne_eq,Prod.mk.injEq,and_true]

theorem card_components {I X : Type} [Fintype I] [Fintype X] {Y : I → Type}
    [∀ i, Fintype (Y i)] [∀ i, Zero (Y i)] (e : X ≃ ((i : I) → Y i))
    (p : X → Prop) (h : ∀ x, p x ↔ ∀ i, e x i ≠ 0) :
    Fintype.card {x // p x} = ∏ i, (Fintype.card (Y i) - 1) := by
  let a : {x // p x} ≃ ((i : I) → {y : Y i // y ≠ 0}) :=
    (e.subtypeEquiv (q:=fun f => ∀ i, f i ≠ 0) h).trans
      (Equiv.subtypePiEquivPi (p:=fun (i : I) (y : Y i) => y ≠ 0))
  rw [Fintype.card_congr a,Fintype.card_pi]
  apply Fintype.prod_congr
  intro i
  rw [Fintype.card_subtype_compl (fun x : Y i => x=0),Fintype.card_subtype_eq]

theorem card_good :
    Fintype.card {x : Row K // Good K x} = ∏ i, ((q K ho i)^2 - 1) := by
  obtain ⟨L,_,_,ψ,hψ⟩ := character ho
  rw [card_components (pairEquiv K ho ψ hψ) _ (good_iff K ho ψ hψ)]
  apply Fintype.prod_congr
  intro i
  rw [Fintype.card_prod,field_size K ho ψ hψ,pow_two]

def t : ℕ := ∏ i, (q K ho i - 1)

theorem card_units :
    Fintype.card {x : R K // Invertible K x} = t K ho := by
  obtain ⟨L,_,_,ψ,hψ⟩ := character ho
  rw [card_components (coordEquiv K ho ψ hψ) _ (invertible_iff K ho ψ hψ)]
  simp only [field_size K ho ψ hψ,t]

end TwoPair.Bin.Spectrum
