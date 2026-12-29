module

public import TwoPair.Binary

/-!
# The binary label criterion

We factor the four correlation equations summed at each shift. No independence
assumption or probabilistic estimate is needed. On normalized sign words the
four labels are the two reversal masks and the two within-pair products, in
negative-indicator notation.
-/

@[expose] public section

namespace TwoPair.Bin

open Finset
variable {G : Type} [AddCommGroup G]

abbrev Words (G : Type) := Fin 4 → G → Bit

def signs (X : Words G) (i : Fin 4) (x : G) := sgn (X i x)

def bits (f : Fin 4 → G → ℤ) (i : Fin 4) (x : G) : Bit := if f i x = 1 then 0 else 1

omit [AddCommGroup G] in
theorem signs_bits {f : Fin 4 → G → ℤ} (hf : Signs f) : signs (bits f) = f := by
  funext i x
  rcases hf i x with hi | hi <;> simp [signs, bits, hi]

omit [AddCommGroup G] in
theorem signs_ok (X : Words G) : Signs (signs X) := fun i x => sgn_sign (X i x)

def A (X : Words G) := X 0 + rev (X 0)
def B (X : Words G) := X 2 + rev (X 2)
def S (X : Words G) := X 0 + X 1
def T (X : Words G) := X 2 + X 3
def V (X : Words G) := S X + T X

/-- The normalization fixes one letter per word. The symmetry requirements
are precisely the two mask equalities. -/
structure Paired (X : Words G) : Prop where
  origin (i : Fin 4) : X i 0 = 0
  left : Label (S X)
  right : Label (T X)

theorem label_A (X : Words G) : Label (A X) := label_mirror _
theorem label_B (X : Words G) : Label (B X) := label_mirror _

theorem Paired.label_V {X : Words G} (hx : Paired X) : Label (V X) :=
  hx.left.add hx.right

theorem masks_eq_iff (X : Words G) (i j : Fin 4) (x : G) :
    signs X i x * signs X i (-x) = signs X j x * signs X j (-x) ↔
      (X i + X j) (-x) = (X i + X j) x := by
  simp only [signs, ← sgn_add, sgn_eq_iff, Pi.add_apply]
  generalize X i x = a; generalize X i (-x) = b
  generalize X j x = c; generalize X j (-x) = d
  revert a b c d
  decide

theorem Paired.masks {X : Words G} (hx : Paired X) (i j : Fin 4)
    (hij : i.val / 2 = j.val / 2) (x : G) :
    signs X i x * signs X i (0-x) = signs X j x * signs X j (0-x) := by
  rw [zero_sub, masks_eq_iff]
  have h : i = j ∨ i=0 ∧ j=1 ∨ i=1 ∧ j=0 ∨ i=2 ∧ j=3 ∨ i=3 ∧ j=2 := by omega
  rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [twice]
  · exact hx.left.symm _
  · rw [add_comm]; exact hx.left.symm _
  · exact hx.right.symm _
  · rw [add_comm]; exact hx.right.symm _

theorem paired_bits {f : Fin 4 → G → ℤ} (hs : Signs f) (hz : ∀ i, f i 0 = 1)
    (hm : ∀ i j : Fin 4, i.val / 2 = j.val / 2 →
      ∀ x, f i x * f i (0-x) = f j x * f j (0-x)) : Paired (bits f) := by
  have h0 (i : Fin 4) : bits f i 0 = 0 := by simp [bits, hz]
  have hl (i j : Fin 4) (hij : i.val / 2 = j.val / 2) :
      Label (bits f i + bits f j) := by
    refine ⟨by simp [h0], fun x => ?_⟩
    apply (masks_eq_iff _ i j x).mp
    rw [signs_bits hs]
    simpa only [zero_sub] using hm i j hij x
  exact ⟨h0,hl 0 1 (by decide),hl 2 3 (by decide)⟩

variable [Fintype G]

theorem to_hyp {X : Words G} (hx : Paired X)
    (hc : ∀ d, d ≠ 0 → total (signs X) d = 0) : Hyp 0 (signs X) :=
  ⟨signs_ok X, hc, hx.masks⟩

def wt (a : G → Bit) := ∑ x, ival (a x)

def hits (a : G → Bit) (d : G) := ∑ x, ival (a x) * ival (a (x+d))

theorem corr_sgn (a : G → Bit) (d : G) :
    corr (fun x => sgn (a x)) (fun x => sgn (a x)) d =
      Fintype.card G - 4 * wt a + 4 * hits a d := by
  have shift : (∑ x, ival (a (x+d))) = wt a :=
    Equiv.sum_comp (Equiv.addRight d) (fun x => ival (a x))
  have ex (x : G) : sgn (a x) * sgn (a (x+d)) =
      1 - 2 * ival (a x) - 2 * ival (a (x+d)) + 4 * (ival (a x)*ival (a (x+d))) := by
    unfold sgn
    ring
  simp only [corr, ex, sum_add_distrib, sum_sub_distrib, ← mul_sum, shift, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  unfold wt hits
  ring

theorem total_sgn (X : Words G) (d : G) :
    total (signs X) d =
      4 * ((Fintype.card G : ℤ) - (∑ i, wt (X i)) + ∑ i, hits (X i) d) := by
  unfold total signs
  simp only [corr_sgn, Fin.sum_univ_four]
  ring

theorem hits_cast (a : G → Bit) (d : G) :
    (hits a d : Bit) = conv (rev a) a d := by
  simp only [hits, Int.cast_sum, Int.cast_mul, ival_cast, conv]
  apply Fintype.sum_equiv (Equiv.neg G)
  intro x
  simp [rev, add_comm]

theorem Paired.even_weight {X : Words G} (hx : Paired X) (ho : Odd (Fintype.card G)) :
    ((∑ i, wt (X i) : ℤ) : Bit) = 0 := by
  have e := hx.label_V.sum ho
  simpa only [Int.cast_sum, Int.cast_add, wt, ival_cast, Fin.sum_univ_four, V, S, T, Pi.add_apply,
    sum_add_distrib, add_assoc] using e

theorem pair_conv (a b : G → Bit) (hs : Label (a+b)) :
    conv (rev a) a + conv (rev b) b = conv (a+b) ((a+b) + (a+rev a)) := by
  let s := a + b
  have hb : b = a + s := by rw [show s = a+b from rfl, ← add_assoc, add_twice, zero_add]
  have hr : rev b = rev a + s := by
    funext x
    change b (-x) = a (-x) + s x
    rw [← show s (-x) = s x from hs.symm x]
    change _ = _ + (a (-x)+b (-x))
    rw [← add_assoc, twice, zero_add]
  change _ = conv s (s + (a + rev a))
  rw [hr,hb]
  simp only [add_conv, conv_add, conv_comm (rev a) s]
  rw [← add_assoc, ← add_assoc, ← add_assoc, add_twice, zero_add]
  abel

def det (p q a b : G → Bit) := conv p (p+a) + conv q (q+b)

theorem cast_hits {X : Words G} (hx : Paired X) (d : G) :
    ((∑ i, hits (X i) d : ℤ) : Bit) = det (S X) (T X) (A X) (B X) d := by
  simp only [Int.cast_add, hits_cast, Fin.sum_univ_four]
  rw [add_assoc (_+_)]
  exact congrFun (congrArg₂ (· + ·) (pair_conv (X 0) (X 1) hx.left)
    (pair_conv (X 2) (X 3) hx.right)) d

theorem det_label {p q a b : G → Bit} (hp : Label p) (hq : Label q) (ha : Label a)
    (hb : Label b) (ho : Odd (Fintype.card G)) : Label (det p q a b) :=
  (hp.convolve (hp.add ha) ho).add (hq.convolve (hq.add hb) ho)

def ModOK (f : Fin 4 → G → ℤ) (m : ℤ) := ∀ d, d ≠ 0 → m ∣ total f d

theorem mod8_shift {X : Words G} (hx : Paired X) (ho : Odd (Fintype.card G)) (d : G) :
    8 ∣ total (signs X) d ↔ det (S X) (T X) (A X) (B X) d = 1 := by
  rw [total_sgn]
  have four (v : ℤ) : 8 ∣ 4 * v ↔ (v : Bit) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  have hc : (Fintype.card G : Bit) = 1 := by
    obtain ⟨k,hk⟩ := ho
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one,
      show (2 : Bit) = 0 by decide, zero_mul, zero_add]
  rw [four, Int.cast_add, Int.cast_sub, Int.cast_natCast, hc,
    hx.even_weight ho, sub_zero, cast_hits hx]
  generalize det (S X) (T X) (A X) (B X) d = b
  revert b
  decide

variable [DecidableEq G]

/-- A determinant-one condition in the symmetric binary convolution algebra. -/
theorem mod8_iff {X : Words G} (hx : Paired X) (ho : Odd (Fintype.card G)) :
    ModOK (signs X) 8 ↔ det (S X) (T X) (A X) (B X) = E := by
  constructor
  · intro hc
    ext d
    by_cases hd : d=0
    · rw [hd, (det_label hx.left hx.right (label_A X) (label_B X) ho).zero, label_E.zero]
    simpa [E, hd] using (mod8_shift hx ho d).mp (hc d hd)
  · intro he d hd
    rw [mod8_shift hx ho, he, E, ite_eq_right hd]

omit [DecidableEq G] in
/-- Write the determinant in terms of the product of all four words and the
difference of their two masks. -/
theorem det_product (p q a b : G → Bit) :
    det p q a b = (conv (p+q) (p+q) + conv a (p+q)) + conv (a+b) q := by
  simp only [det, add_conv, conv_add, conv_comm q p, conv_comm a p,
    conv_comm b q]
  have hs (x y z : G → Bit) : x + y + (y + z) = x+z := by
    rw [add_assoc, ← add_assoc y, add_twice, zero_add]
  rw [hs]
  have hh (x y : G → Bit) : x + y + y = x := by rw [add_assoc, add_twice, add_zero]
  rw [← add_assoc _ (conv a q), ← add_assoc _ _ (conv a q), hh]
  abel

/-- Opposite masks away from the centre. The bit of `E` at zero is zero. -/
def Opposite (X : Words G) : Prop := A X + B X = E

def recover (a v : G → Bit) := E + (conv v v + conv a v)

theorem opposite_iff {X : Words G} (hx : Paired X) (ho : Odd (Fintype.card G))
    (hop : Opposite X) : ModOK (signs X) 8 ↔ T X = recover (A X) (V X) := by
  rw [mod8_iff hx ho, det_product, hop, hx.right.unit ho]
  unfold recover V
  generalize conv (S X + T X) (S X + T X) + conv (A X) (S X + T X) = b
  constructor
  · intro he
    rw [← he, add_comm b, add_assoc, add_twice, add_zero]
  · intro he
    rw [he, add_left_comm, add_twice, add_zero]

end TwoPair.Bin
