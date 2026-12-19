module

public import TwoPair.FourthPowers
public import TwoPair.Reversal

/-!
# What the central slice retains

The rotated quadruple has a visible central slice. Its pairwise products
on that slice recover all pairwise products of the common-cut input.
This rules out a common mask at every shared reflection.
-/

@[expose] public section

namespace TwoPair.Sparse

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {f : Fin 4 → G → ℤ} {g : Fin 4 → H → ℤ}

omit [AddCommGroup G] in
theorem extend_axis (hf : Signs f) (hc : CommonCut f) (hg : Encoded g) (x : G) (i : Fin 4) :
    extend f g 0 (x,0) * extend f g i (x,0) = f 0 x * f i x := by
  have e := hc x
  have a := hf 0 x
  have b := hf 1 x
  have c := hf 2 x
  have d := hf 3 x
  have raw0 : (fun j => raw f g j (x,0)) = ![f 1 x,f 0 x,f 3 x,f 2 x] := by
    have e₁ : (if f 0 x = f 1 x then f 0 x else -f 0 x) = f 1 x := by
      rcases a with h|h <;> rcases b with k|k <;> simp [h,k]
    have e₂ : (if f 2 x = f 3 x then f 2 x else -f 2 x) = f 3 x := by
      rcases c with h|h <;> rcases d with k|k <;> simp [h,k]
    funext j
    have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hj with rfl|rfl|rfl|rfl <;> simp [raw,rotate,box,reflected,hg.centre,keep,drop] <;>
      split <;> simp_all
  rw [extend, words, words, raw0]
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hi with rfl|rfl|rfl|rfl <;>
    rcases a with ha|ha <;> rcases b with hb|hb <;> rcases c with hc|hc <;>
    rcases d with hd|hd <;> rw [ha,hb,hc,hd] at e ⊢ <;> first | contradiction | decide +kernel

variable [Fintype H] [DecidableEq H]

omit [AddCommGroup G] in
theorem extend_four (hf : Signs f) (hc : CommonCut f) (hg : Split g) (x : G) (y : H) :
    four (extend f g) (x,y) = 1 ↔ y = 0 := by
  have p := extend_cut hf hc hg 0 (.inl rfl) x y
  have q := extend_cut hf hc hg 2 (.inr rfl) x y
  change extend f g 0 (x,y) * extend f g 1 (x,y) = _ at p
  change extend f g 2 (x,y) * extend f g 3 (x,y) = _ at q
  rw [four,p,q]
  by_cases e : y = 0
  · rw [ite_eq_left e,ite_eq_left e]
    split <;> simp [e]
  rw [ite_eq_right e,ite_eq_right e]
  exact hg.enc.four y

variable [Fintype G] {h : G}

theorem extend_no_common [Nontrivial G] (ho : Odd (Fintype.card G)) (hf : Hyp h f)
    (hc : CommonCut f) (hg : Split g) (k : G × H) :
    ¬ ∀ i x, mask k (extend f g i) x = mask k (extend f g 0) x := by
  rintro he
  obtain ⟨s,t⟩ := k
  have hz := extend_paired hf hc hg
  have eq (i : Fin 4) (x : G × H) :
      extend f g 0 x * extend f g i x =
      extend f g 0 ((s,t)-x) * extend f g i ((s,t)-x) :=
    (masks_iff (hz.sign _ _) (hz.sign _ _) (hz.sign _ _) (hz.sign _ _)).mp (he i x).symm
  have et : t = 0 := by
    have e (i j : Fin 4) :
        extend f g i (0,0) * extend f g j (0,0) =
        extend f g i (s,t) * extend f g j (s,t) := by
      have a := (masks_iff (hz.sign i (0,0)) (hz.sign j (0,0))
        (hz.sign i ((s,t)-(0,0))) (hz.sign j ((s,t)-(0,0)))).mp
        ((he i _).trans (he j _).symm)
      simpa using a
    apply (extend_four hf.sign hc hg s t).mp
    rw [four,← e,← e]
    exact (extend_four hf.sign hc hg 0 0).mpr rfl
  subst t
  have hm (i : Fin 4) (x : G) : mask s (f 0) x = mask s (f i) x := by
    apply (masks_iff (hf.sign _ _) (hf.sign _ _) (hf.sign _ _) (hf.sign _ _)).mpr
    simpa only [Prod.mk_sub_mk,sub_zero,extend_axis hf.sign hc hg.enc] using eq i (x,0)
  have hv : Hyp s f := ⟨hf.sign,hf.zero,fun i j _ x => (hm i x).symm.trans (hm j x)⟩
  have hw := (common_iff_four hf.sign).mp hc
  exact hv.obstruction ho (hm 2) (fun x y => (hw x).trans (hw y).symm)

end TwoPair.Sparse
