module

public import TwoPair.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reversal channels of four complementary sign sequences

The reflection `x ↦ h - x` works for any `h`, including on groups of even order.
On sign inputs the integer channels equal the half-sum and half-difference with
the reflected sequence. Testing equality of signs avoids division.
-/

@[expose] public section

namespace TwoPair

variable {G : Type} [AddCommGroup G]

/-- A complementary quadruple with reversal masks agreeing within the pairs
`(0,1)` and `(2,3)`. The two pairs may have different masks. -/
structure Hyp [Fintype G] (h : G) (f : Fin 4 → G → ℤ) : Prop where
  sign (i : Fin 4) (x : G) : f i x = 1 ∨ f i x = -1
  zero (d : G) : d ≠ 0 → (∑ i : Fin 4, corr (f i) (f i) d) = 0
  masks (i j : Fin 4) : i.val / 2 = j.val / 2 →
    ∀ x, f i x * f i (h - x) = f j x * f j (h - x)

/-- The input sequence for a channel, ignoring parity. -/
def source (p : Fin 8) : Fin 4 := ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Channels 0 to 3 are even, channels 4 to 7 odd. -/
def channel (h : G) (f : Fin 4 → G → ℤ) (p : Fin 8) (x : G) : ℤ :=
  if f (source p) (h - x) = eps p * f (source p) x then f (source p) x else 0

/-- Reflection acts on each channel by its prescribed sign. -/
theorem channel_neg (h : G) (f : Fin 4 → G → ℤ) (p : Fin 8) (x : G) :
    channel h f p (h - x) = eps p * channel h f p x := by
  unfold channel
  rw [sub_sub_cancel]
  have hε : eps p * eps p = 1 := by unfold eps; split <;> decide
  have flip (a b : ℤ) : a = eps p * b ↔ b = eps p * a := by
    constructor <;> intro eq <;> rw [eq, ← mul_assoc, hε, one_mul]
  simp only [flip (f (source p) x), mul_ite, mul_zero]
  split <;> first | assumption | rfl

private theorem channel_even (h : G) (f : Fin 4 → G → ℤ) (i : Fin 4) (x : G) :
    channel h f (Fin.castAdd 4 i) x = if f i (h - x) = f i x then f i x else 0 := by
  have src : ∀ j : Fin 4, source (Fin.castAdd 4 j) = j := by decide
  have par : ∀ j : Fin 4, eps (Fin.castAdd 4 j) = 1 := by decide
  rw [channel, src, par, one_mul]

private theorem channel_odd (h : G) (f : Fin 4 → G → ℤ) (i : Fin 4) (x : G) :
    channel h f (Fin.natAdd 4 i) x = if f i (h - x) = -f i x then f i x else 0 := by
  have src : ∀ j : Fin 4, source (Fin.natAdd 4 j) = j := by decide
  have par : ∀ j : Fin 4, eps (Fin.natAdd 4 j) = -1 := by decide
  rw [channel, src, par, neg_one_mul]

private theorem split_product {u v w z : ℤ}
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (hw : w = 1 ∨ w = -1) (hz : z = 1 ∨ z = -1) :
    2 * ((if v = u then u else 0) * (if z = w then w else 0) +
      (if v = -u then u else 0) * (if z = -w then w else 0)) = u * w + z * v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hw with rfl | rfl <;> rcases hz with rfl | rfl <;> decide

variable [Fintype G] {h : G} {f : Fin 4 → G → ℤ}

/-- Reflection swaps the endpoints of a shifted pair without changing its total
contribution. The even and odd correlations thus sum to the original correlation. -/
private theorem corr_split (hs : ∀ i x, f i x = 1 ∨ f i x = -1) (i : Fin 4) (d : G) :
    corr (channel h f (Fin.castAdd 4 i)) (channel h f (Fin.castAdd 4 i)) d +
    corr (channel h f (Fin.natAdd 4 i)) (channel h f (Fin.natAdd 4 i)) d =
    corr (f i) (f i) d := by
  have shift (x : G) : h - (x + d) + d = h - x := by
    rw [sub_add_eq_sub_sub, sub_add_cancel]
  let swap : G ≃ G :=
    { toFun := fun x => h - (x + d)
      invFun := fun x => h - (x + d)
      left_inv := by intro x; dsimp; rw [shift, sub_sub_cancel]
      right_inv := by intro x; dsimp; rw [shift, sub_sub_cancel] }
  have reflect : (∑ x : G, f i (h - (x + d)) * f i (h - x)) = corr (f i) (f i) d := by
    apply Fintype.sum_equiv swap
    intro x
    change _ = f i (h - (x + d)) * f i (h - (x + d) + d)
    rw [shift]
  suffices eq : 2 * (corr (channel h f (Fin.castAdd 4 i)) (channel h f (Fin.castAdd 4 i)) d +
      corr (channel h f (Fin.natAdd 4 i)) (channel h f (Fin.natAdd 4 i)) d) =
      corr (f i) (f i) d + corr (f i) (f i) d by omega
  conv_rhs => arg 2; rw [← reflect]
  unfold corr
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [channel_even, channel_odd]
  exact split_product (hs i x) (hs i (h - x)) (hs i (x + d)) (hs i (h - (x + d)))

/-- The eight channels preserve the total autocorrelation of the quadruple. -/
theorem channel_total (hs : ∀ i x, f i x = 1 ∨ f i x = -1) (h d : G) :
    (∑ p : Fin 8, corr (channel h f p) (channel h f p) d) = ∑ i : Fin 4, corr (f i) (f i) d := by
  rw [Fin.sum_univ_add (a := 4) (b := 4), ← Finset.sum_add_distrib]
  simp only [corr_split hs]

/-- Complementarity gives the desired total at every shift. -/
theorem channel_sum [DecidableEq G] (hf : Hyp h f) (d : G) :
    (∑ p : Fin 8, corr (channel h f p) (channel h f p) d) =
      if d = 0 then 4 * (Fintype.card G : ℤ) else 0 := by
  rw [channel_total hf.sign h d]
  by_cases hd : d = 0
  · subst d
    have sq (i : Fin 4) (x : G) : f i x * f i x = 1 := by
      rcases hf.sign i x with eq | eq <;> rw [eq] <;> decide
    simp [corr, sq]
  · rw [ite_eq_right hd, hf.zero d hd]

private theorem mask_choice {u v w z : ℤ}
    (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (hw : w = 1 ∨ w = -1) (hz : z = 1 ∨ z = -1) :
    u * v = w * z ↔ (z = -w ↔ v ≠ u) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hw with rfl | rfl <;> rcases hz with rfl | rfl <;> decide

private theorem sign_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

omit [Fintype G] in
private theorem cell_sign_iff_mask (hs : ∀ i x, f i x = 1 ∨ f i x = -1)
    (h : G) (c : Cell) (hc : c.Valid) (x : G) :
    ((∑ p : Fin 8, c.coeff p * channel h f p x) = 1 ∨
      (∑ p : Fin 8, c.coeff p * channel h f p x) = -1) ↔
      f c.e x * f c.e (h - x) = f c.o x * f c.o (h - x) := by
  have ce (i : Fin 4) : c.coeff (Fin.castAdd 4 i) = if i = c.e then c.a else 0 := by
    change (if i.val = c.e.val then c.a else if i.val = c.o.val + 4 then c.c else 0) = _
    simp only [ite_eq_right (show i.val ≠ c.o.val + 4 by omega), Fin.ext_iff]
  have co (i : Fin 4) : c.coeff (Fin.natAdd 4 i) = if i = c.o then c.c else 0 := by
    change (if 4 + i.val = c.e.val then c.a else if 4 + i.val = c.o.val + 4 then c.c else 0) = _
    simp only [ite_eq_right (show i.val + 4 ≠ c.e.val by omega), Fin.ext_iff, Nat.add_comm 4 i.val,
      Nat.add_right_cancel_iff]
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [ce, co, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    channel_even, channel_odd]
  simp only [mul_ite, mul_zero]
  rw [mask_choice (hs c.e x) (hs c.e (h - x)) (hs c.o x) (hs c.o (h - x))]
  have he := sign_mul hc.2.1 (hs c.e x)
  have ho := sign_mul hc.2.2 (hs c.o x)
  -- Two active signs give an even sum. Exactly one must be active.
  by_cases e : f c.e (h - x) = f c.e x <;> by_cases o : f c.o (h - x) = -f c.o x <;>
    simp [e, o] <;> omega

/-- A cell only sees one matching pair. No comparison between the pairs occurs. -/
theorem cell_sign (hf : Hyp h f) (c : Cell) (hc : c.Valid) (x : G) :
    (∑ p : Fin 8, c.coeff p * channel h f p x) = 1 ∨
    (∑ p : Fin 8, c.coeff p * channel h f p x) = -1 :=
  (cell_sign_iff_mask hf.sign h c hc x).mpr (hf.masks _ _ hc.1 x)

omit [Fintype G] in
/-- A sign output forces equality of the two masks read by this cell. -/
theorem cell_mask (hs : ∀ i x, f i x = 1 ∨ f i x = -1) (h : G)
    (c : Cell) (hc : c.Valid) (x : G)
    (he : (∑ p : Fin 8, c.coeff p * channel h f p x) = 1 ∨
      (∑ p : Fin 8, c.coeff p * channel h f p x) = -1) :
    f c.e x * f c.e (h - x) = f c.o x * f c.o (h - x) :=
  (cell_sign_iff_mask hs h c hc x).mp he

end TwoPair
