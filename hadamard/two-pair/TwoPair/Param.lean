module

public import TwoPair.Normalize

/-!
# All solutions of the first modular test

Fix the negative indicators of the fourfold product and of the mask
discrepancy. These labels need only generate the unit ideal together.
A Bézout identity provides an invertible change of coordinates. One new
coordinate is forced, the other runs through all symmetric labels.
-/

@[expose] public section

namespace TwoPair.Bin

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Linear combination with coefficients in the binary convolution algebra. -/
def lin (a b p q : G → Bit) := conv a p + conv b q

theorem lin_swap (a b p q : G → Bit) : lin a b p q = lin b a q p :=
  add_comm _ _

theorem lin_comm (a b p q : G → Bit) : lin a b p q = lin p q a b := by
  unfold lin
  rw [conv_comm a, conv_comm b]

theorem lin_label {a b p q : G → Bit} (ha : Label a) (hb : Label b)
    (hp : Label p) (hq : Label q) (ho : Odd (Fintype.card G)) : Label (lin a b p q) :=
  (ha.convolve hp ho).add (hb.convolve hq ho)

theorem lin_elim (a b p q x y : G → Bit) :
    lin a b (lin p b x y) (lin q a x y) = conv (lin a b p q) x := by
  simp only [lin, conv_add, add_conv, ← conv_assoc]
  rw [conv_comm b a, add_add_add_comm, add_twice, add_zero]

theorem lin_second (a b p q x y : G → Bit) :
    lin q p (lin p b x y) (lin q a x y) = conv (lin a b p q) y := by
  rw [lin_swap p b, lin_swap q a, lin_elim, lin_comm, lin_swap]

theorem det_lin (s t a b : G → Bit) :
    det s t a b = lin (s+t) (a+b) (a+(s+t)) t := by
  rw [det_product, lin, conv_add (s+t) a, conv_comm (s+t) a, add_comm (conv a _)]

theorem det_three (v d a t : G → Bit) :
    det (v+t) t a (a+d) = lin v d (a+v) t := by
  rw [det_lin, add_assoc v, add_twice, add_zero, ← add_assoc a, add_twice, zero_add]

variable [DecidableEq G] {v d p q a t : G → Bit}

/-- The fourfold product `v` and mask discrepancy `d` are jointly admissible.
The witnesses are a fixed choice of Bézout coefficients. -/
structure Bezout (v d p q : G → Bit) : Prop where
  prod : Label v
  diff : Label d
  fst : Label p
  snd : Label q
  unit : lin v d p q = E

def genA (v d p z : G → Bit) := v + (p + conv d z)
def genT (v q z : G → Bit) := q + conv v z

def coord (v p q a t : G → Bit) := lin q p (a+v) t

theorem Bezout.genA_label (h : Bezout v d p q) (ho : Odd (Fintype.card G))
    {z : G → Bit} (hz : Label z) : Label (genA v d p z) :=
  h.prod.add (h.fst.add (h.diff.convolve hz ho))

theorem Bezout.genT_label (h : Bezout v d p q) (ho : Odd (Fintype.card G))
    {z : G → Bit} (hz : Label z) : Label (genT v q z) :=
  h.snd.add (h.prod.convolve hz ho)

theorem Bezout.coord_label (h : Bezout v d p q) (ho : Odd (Fintype.card G))
    (ha : Label a) (ht : Label t) : Label (coord v p q a t) :=
  lin_label h.snd h.fst (ha.add h.prod) ht ho

private theorem Bezout.gen_lin (h : Bezout v d p q) (ho : Odd (Fintype.card G))
    (z : G → Bit) :
    genA v d p z + v = lin p d E z ∧ genT v q z = lin q v E z := by
  simp only [genA, genT, lin, conv_comm p E, conv_comm q E, h.fst.unit ho,
    h.snd.unit ho, and_true]
  rw [add_comm v, add_assoc, add_twice, add_zero]

/-- Every value of the free parameter works. -/
theorem Bezout.make (h : Bezout v d p q) (ho : Odd (Fintype.card G)) (z : G → Bit) :
    let a := genA v d p z
    let t := genT v q z
    det (v+t) t a (a+d) = E := by
  dsimp only
  rw [det_three, (h.gen_lin ho z).1, (h.gen_lin ho z).2, lin_elim, h.unit, label_E.unit ho]

/-- Distinct parameters cannot produce the same two labels. -/
theorem Bezout.read_make (h : Bezout v d p q) (ho : Odd (Fintype.card G))
    {z : G → Bit} (hz : Label z) :
    coord v p q (genA v d p z) (genT v q z) = z := by
  rw [coord, (h.gen_lin ho z).1, (h.gen_lin ho z).2, lin_second, h.unit, hz.unit ho]

/-- Each passing pair of labels is produced, even over rings with zero divisors. -/
theorem Bezout.make_read (h : Bezout v d p q) (ho : Odd (Fintype.card G))
    (ha : Label a) (ht : Label t) (he : det (v+t) t a (a+d) = E) :
    genA v d p (coord v p q a t) = a ∧ genT v q (coord v p q a t) = t := by
  rw [det_three] at he
  have hu : lin p d v q = E := by
    rw [lin, conv_comm p v]
    exact h.unit
  have e₁ := lin_elim p d v q (a+v) t
  have e₂ := lin_second p d v q (a+v) t
  rw [he, hu, (ha.add h.prod).unit ho] at e₁
  rw [he, hu, ht.unit ho] at e₂
  rw [lin, conv_comm p E, h.fst.unit ho] at e₁
  rw [lin, conv_comm q E, h.snd.unit ho] at e₂
  unfold genA genT coord
  rw [e₁, e₂, add_left_comm, add_twice, add_zero]
  exact ⟨rfl, rfl⟩

/-- Characterization for fixed product and fixed mask discrepancy. -/
theorem Bezout.iff (h : Bezout v d p q) (ho : Odd (Fintype.card G))
    (ha : Label a) (ht : Label t) :
    det (v+t) t a (a+d) = E ↔
      ∃! z, Label z ∧ genA v d p z = a ∧ genT v q z = t := by
  constructor
  · intro hd
    refine ⟨coord v p q a t, ⟨h.coord_label ho ha ht, h.make_read ho ha ht hd⟩, ?_⟩
    rintro z ⟨hz,rfl,rfl⟩
    exact (h.read_make ho hz).symm
  · rintro ⟨z,⟨_,rfl,rfl⟩,_⟩
    exact h.make ho z

/-- Any actual solution supplies Bézout coefficients, without dividing by a label. -/
theorem necessary {X : Words G} (hx : Paired X) (ho : Odd (Fintype.card G))
    (hm : ModOK (signs X) 8) :
    Bezout (V X) (A X+B X) (A X+V X) (T X) :=
  ⟨hx.label_V, (label_A X).add (label_B X), (label_A X).add hx.label_V, hx.right,
    (det_lin _ _ _ _).symm.trans ((mod8_iff hx ho).mp hm)⟩

end TwoPair.Bin
