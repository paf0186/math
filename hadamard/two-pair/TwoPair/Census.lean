module

public import TwoPair.Selectors

/-!
# Exact count of normalized, invariant words passing modulo eight

Here the objects counted really are quadruples of binary negative
indicators. The only restrictions are normalization, multiplier
invariance, the two paired masks and the modular test.
-/

@[expose] public section
noncomputable section
namespace TwoPair.Bin.Spectrum

open scoped Classical

variable {m : ℕ} [NeZero m] (K : Subgroup (ZMod m)ˣ) (ho : Odd m)

abbrev Candidates := {X : Words (ZMod m) //
  Paired X ∧ (∀ i, Fixed K (X i)) ∧ ModOK (signs X) 8}

abbrev Codes := Labels K (anyRow K) × Row K

def fromCode (c : ZMod m → Bit) (w : Codes K) : Words (ZMod m) :=
  let v := w.1.val.1.1.val
  let d := w.1.val.1.2.val
  let a := w.1.val.2.1.val
  let t := w.1.val.2.2.val
  build c a (a+d) (v+t) t w.2.1.val w.2.2.val

variable {c : ZMod m → Bit} (hc : Orientation c) (hf : Fixed K c)

def produce (w : Codes K) : Candidates K := by
  obtain ⟨⟨⟨⟨v,d⟩,a,t⟩,h,_⟩,u,l⟩ := w
  have hs := v.property.1.add t.property.1
  have hb := a.property.1.add d.property.1
  refine ⟨build c a.val _ _ t.val u.val l.val,
    build_paired hc hs t.property.1 u.property.1 l.property.1,
    fixed_build K hf a.property.2 (a.property.2.add d.property.2)
      (v.property.2.add t.property.2) t.property.2 u.property.2 l.property.2,?_⟩
  exact (build_mod8 (odd_card ho) hc a.property.1 hb hs t.property.1
    u.property.1 l.property.1).mpr h

def read (X : Candidates K) : Codes K := by
  obtain ⟨X,hx,hw,hm⟩ := X
  have ha : Fixed K (A X) := (hw 0).add (hw 0).rev
  have hb : Fixed K (B X) := (hw 2).add (hw 2).rev
  have hs : Fixed K (S X) := (hw 0).add (hw 1)
  have ht : Fixed K (T X) := (hw 2).add (hw 3)
  refine ⟨⟨((⟨V X,hx.label_V,hs.add ht⟩,⟨A X+B X,(label_A X).add (label_B X),ha.add hb⟩),
    (⟨A X,label_A X,ha⟩,⟨T X,hx.right,ht⟩)),?_,trivial⟩,
    ⟨seed c (X 0),hc.seed_label (hx.origin 0),(hw 0).add (hf.mul ha)⟩,
    ⟨seed c (X 2),hc.seed_label (hx.origin 2),(hw 2).add (hf.mul hb)⟩⟩
  change det (V X + T X) (T X) (A X) (A X+(A X+B X)) = E
  rw [V,add_assoc,add_twice,add_zero,← add_assoc,add_twice,zero_add]
  exact (mod8_iff hx (odd_card ho)).mp hm

theorem produce_read (X : Candidates K) :
    produce K ho hc hf (read K ho hc hf X) = X := by
  apply Subtype.ext
  change build c (A X.val) (A X.val+(A X.val+B X.val)) (V X.val + T X.val)
    (T X.val) (seed c (X.val 0)) (seed c (X.val 2)) = X.val
  rw [V,add_assoc (S X.val),add_twice,add_zero,← add_assoc,add_twice,zero_add,reconstruct]

omit [NeZero m] in
include hc in
theorem seed_orient {a u : ZMod m → Bit} (ha : Label a) (hu : Label u) :
    seed c (orient c a u) = u := by
  rw [seed,hc.mirror ha hu,orient,add_assoc,add_twice,add_zero]

theorem read_produce (w : Codes K) : read K ho hc hf (produce K ho hc hf w) = w := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext
        change V (fromCode K c w) = w.1.val.1.1.val
        simp only [V,fromCode,build_S,build_T,add_assoc,add_twice,add_zero]
      · apply Subtype.ext
        change A (fromCode K c w) + B (fromCode K c w) = w.1.val.1.2.val
        rw [fromCode,build_A hc w.1.val.2.1.property.1 w.2.1.property.1,
          build_B hc (w.1.val.2.1.property.1.add w.1.val.1.2.property.1) w.2.2.property.1,
          ← add_assoc,add_twice,zero_add]
    · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact build_A hc w.1.val.2.1.property.1 w.2.1.property.1
      · exact build_T
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact seed_orient hc w.1.val.2.1.property.1 w.2.1.property.1
    · exact seed_orient hc (w.1.val.2.1.property.1.add w.1.val.1.2.property.1) w.2.2.property.1

def codeEquiv : Codes K ≃ Candidates K :=
  ⟨produce K ho hc hf,read K ho hc hf,read_produce K ho hc hf,produce_read K ho hc hf⟩

/-- The full cyclic count. All cycles of doubling are included, even fixed
points and those coming from short multiplier orbits. -/
theorem candidates_count (hk : Odd (Fintype.card K)) :
    Fintype.card (Candidates K) =
      (2^Fintype.card (Site K))^2 * ∏ i, q K ho i * ((q K ho i)^2-1) := by
  obtain ⟨c,hc,hf⟩ := selector K ho hk
  rw [← Fintype.card_congr (codeEquiv K ho hc hf),Fintype.card_prod,labels_count,
    Fintype.card_prod,size_R,← pow_two,mul_comm]
  rfl

end TwoPair.Bin.Spectrum
