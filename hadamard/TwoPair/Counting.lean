module

public import TwoPair.Admissible

/-!
# Cardinalities in the invariant label algebra

Keep an optional restriction on the pair (fourfold product, mask difference).
This permits counting the solutions missed by division without repeating
the proof of equal fibre size.
-/

@[expose] public section
noncomputable section
namespace TwoPair.Bin.Spectrum

open scoped Classical
open Finset

variable {m : ℕ} [NeZero m] (K : Subgroup (ZMod m)ˣ) (ho : Odd m)

def Neither (x : Row K) : Prop := ¬ (Invertible K x.1 ∨ Invertible K x.2)

private theorem union_card {X : Type} [Fintype X] (p d : X → Prop) :
    Fintype.card {x // p x ∨ d x} + Fintype.card {x // p x ∧ d x} =
      Fintype.card {x // p x} + Fintype.card {x // d x} := by
  simp only [Fintype.card_subtype,filter_or,filter_and,card_union_add_card_inter]

private theorem count_eq {X : Type} [Fintype X] (p d : X → Prop) [DecidablePred d] (h : ∀ x, d x → p x) :
    Fintype.card {x // p x ∧ ¬d x} + Fintype.card {x // d x} = Fintype.card {x // p x} := by
  have e : (fun x => p x ∧ d x) = d :=
    funext fun x => propext ⟨And.right,fun hd => ⟨h x hd,hd⟩⟩
  have a := card_filter_add_card_filter_not (s:=univ.filter p) d
  simp only [filter_filter,e] at a
  rw [add_comm]
  simp only [Fintype.card_subtype]
  exact a

private theorem prod_card {X : Type} [Fintype X] (p d : X → Prop) :
    Fintype.card {x : X × X // p x.1 ∧ d x.2} =
      Fintype.card {x // p x} * Fintype.card {x // d x} := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivProd (p:=p) (q:=d)),Fintype.card_prod]

theorem card_neither :
    Fintype.card {x : Row K // Good K x ∧ Neither K x} =
     (∏ i, ((q K ho i)^2-1)) + (t K ho)^2 - 2 * (r K*t K ho) := by
  let p := fun x : Row K => Invertible K x.1
  let d := fun x : Row K => Invertible K x.2
  have hp : Fintype.card {x // p x} = t K ho * r K := by
    have H := prod_card (Invertible K) (fun _ => True)
    rw [card_units K ho,Fintype.card_subtype_true,size_R] at H
    simpa only [p,and_true,r] using H
  have hd : Fintype.card {x // d x} = r K * t K ho := by
    have H := prod_card (fun _ => True) (Invertible K)
    rw [card_units K ho,Fintype.card_subtype_true,size_R] at H
    simpa only [d,true_and,r] using H
  have hb : Fintype.card {x // p x ∧ d x} = (t K ho)^2 := by
    rw [pow_two,← card_units K ho]
    exact prod_card (Invertible K) (Invertible K)
  have h := union_card p d
  rw [hp,hd,hb,mul_comm (t K ho)] at h
  have a := count_eq (Good K) (fun x => p x ∨ d x) (good_of_inv K)
  rw [card_good K ho] at a
  have e : Fintype.card {x : Row K // Good K x ∧ Neither K x} =
      Fintype.card {x : Row K // Good K x ∧ ¬(p x ∨ d x)} :=
    Fintype.card_congr (Equiv.refl _)
  rw [e]
  rw [← a,add_assoc,h,← two_mul,Nat.add_sub_cancel]

def passes (x y : Row K) : Prop :=
  det (x.1.val+y.2.val) y.2.val y.1.val (y.1.val+x.2.val) = E

theorem passes_good (x y : Row K) (h : passes K x y) : Good K x := by
  refine ⟨(⟨y.1.val+x.1.val,y.1.property.1.add x.1.property.1,
    y.1.property.2.add x.1.property.2⟩,y.2),?_⟩
  exact (det_three _ _ _ _).symm.trans h

/-- Every good first row has the same number of completions. -/
def fibreEquiv (x : Row K) (h : Good K x) : R K ≃ {y // passes K x y} :=
  let p := h.choose.1
  let q := h.choose.2
  let hb : Bezout x.1.val x.2.val p.val q.val :=
    ⟨x.1.property.1,x.2.property.1,p.property.1,q.property.1,h.choose_spec⟩
  let hd := odd_card ho
  { toFun z := ⟨(⟨genA x.1.val x.2.val p.val z.val,hb.genA_label hd z.property.1,
        x.1.property.2.add (p.property.2.add (x.2.property.2.convolve z.property.2))⟩,
      ⟨genT x.1.val q.val z.val,hb.genT_label hd z.property.1,
       q.property.2.add (x.1.property.2.convolve z.property.2)⟩), hb.make hd z.val⟩
    invFun y := ⟨coord x.1.val p.val q.val y.val.1.val y.val.2.val,
      hb.coord_label hd y.val.1.property.1 y.val.2.property.1,
      (q.property.2.convolve (y.val.1.property.2.add x.1.property.2)).add
        (p.property.2.convolve y.val.2.property.2)⟩
    left_inv z := Subtype.ext (hb.read_make hd z.property.1)
    right_inv y := by
      have e := hb.make_read hd y.val.1.property.1 y.val.2.property.1 y.property
      exact Subtype.ext (Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)) }

/-- Coordinates are (V,D,A,T), with S=V+T and B=A+D. -/
abbrev Labels (P : Row K → Prop) :=
  {w : Row K × Row K // passes K w.1 w.2 ∧ P w.1}

def fibreDecomp (P : Row K → Prop) :
    Labels K P ≃ ((x : {x : Row K // Good K x ∧ P x}) × {y // passes K x.val y}) where
  toFun w := ⟨⟨w.val.1,passes_good K _ _ w.property.1,w.property.2⟩,w.val.2,w.property.1⟩
  invFun w := ⟨(w.1.val,w.2.val),w.2.property,w.1.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

include ho in
theorem fibre_count (P : Row K → Prop) :
    Fintype.card (Labels K P) = Fintype.card {x // Good K x ∧ P x} * r K := by
  let e := (fibreDecomp K P).trans
    (Equiv.sigmaEquivProdOfEquiv fun x => (fibreEquiv K ho x.val x.property.1).symm)
  rw [Fintype.card_congr e,Fintype.card_prod,size_R]
  rfl

def count : ℕ := ∏ i, q K ho i * ((q K ho i)^2-1)

def anyRow (_ : Row K) : Prop := True

theorem labels_count : Fintype.card (Labels K (anyRow K)) = count K ho := by
  rw [fibre_count K ho,count,prod_mul_distrib,prod_q,mul_comm]
  congr 1
  rw [← card_good K ho]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩)

theorem missed_count : Fintype.card (Labels K (Neither K)) =
    ((∏ i, ((q K ho i)^2-1)) + (t K ho)^2 - 2 * (r K*t K ho)) * r K := by
  rw [fibre_count K ho,card_neither K ho]

end TwoPair.Bin.Spectrum
