module

public import TwoPair.Yang

/-!
# An exact-order product of periodic inputs

The first quadruple needs two matched pairs. In the second quadruple, the
pointwise product in one pair must equal that in the other. In neither factor
do we ask for agreement of all four reversal masks.
-/

@[expose] public section

namespace TwoPair

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def IsSign (x : ℤ) : Prop := x = 1 ∨ x = -1

theorem IsSign.neg {a : ℤ} (ha : IsSign a) : IsSign (-a) := by
  rcases ha with e | e <;> rw [e] <;> unfold IsSign <;> decide

theorem IsSign.mul {a b : ℤ} (ha : IsSign a) (hb : IsSign b) : IsSign (a*b) := by
  rcases ha with h | h <;> rcases hb with k | k <;> rw [h,k] <;> unfold IsSign <;> decide

/-- Pointwise products of the two pairs agree. -/
def CommonCut (f : Fin 4 → G → ℤ) : Prop :=
  ∀ x, f 0 x * f 1 x = f 2 x * f 3 x

/-- The half-sum and half-difference of sign functions, without integer division. -/
def keep (f g : G → ℤ) (x : G) : ℤ := if f x = g x then f x else 0
def drop (f g : G → ℤ) (x : G) : ℤ := if f x = g x then 0 else f x

/-- A live channel carries signs at both ends of a reflection orbit. -/
def OnAt (h : G) (a : G → ℤ) (x : G) : Prop := IsSign (a x) ∧ IsSign (a (h-x))
def OffAt (h : G) (a : G → ℤ) (x : G) : Prop := a x = 0 ∧ a (h-x) = 0

def SplitAt (h : G) (a c : G → ℤ) (x : G) : Prop :=
  (OnAt h a x ∧ OffAt h c x) ∨ (OffAt h a x ∧ OnAt h c x)

def CutAt (h : G) (e f g l : G → ℤ) (x : G) : Prop :=
  (OffAt h e x ∧ OnAt h f x ∧ OnAt h g x ∧ OffAt h l x) ∨
  (OnAt h e x ∧ OffAt h f x ∧ OffAt h g x ∧ OnAt h l x)

theorem splitAt_of_iff {h x : G} {a b : G → ℤ} (ha : ∀ z, IsSign (a z))
    (hc : a x = b x ↔ a (h-x) = b (h-x)) :
    SplitAt h (keep a b) (drop a b) x := by
  by_cases he : a x = b x
  · left
    simp only [OnAt, OffAt, keep, drop, ite_eq_left he, ite_eq_left (hc.mp he)]
    exact ⟨⟨ha _,ha _⟩,trivial,trivial⟩
  · right
    simp only [OnAt, OffAt, keep, drop, ite_eq_right he, ite_eq_right (mt hc.mpr he)]
    exact ⟨⟨trivial,trivial⟩,ha _,ha _⟩

theorem eq_iff_prod {a b c d : ℤ} (ha : IsSign a) (hb : IsSign b)
    (hc : IsSign c) (hd : IsSign d) (he : a*b = c*d) : a=b ↔ c=d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all

theorem masks_iff {a b c d : ℤ} (ha : IsSign a) (hb : IsSign b)
    (hc : IsSign c) (hd : IsSign d) : a*c = b*d ↔ a*b = c*d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

variable [Fintype G] [Fintype H] {u : Fin 4 → G → ℤ} {h : G}

/-- Equality of masks makes the two-channel support invariant under reflection. -/
theorem Hyp.cut_eq (hf : Hyp h u) (i j : Fin 4) (hij : i.val / 2 = j.val / 2) (x : G) :
    u i x = u j x ↔ u i (h-x) = u j (h-x) :=
  eq_iff_prod (hf.sign i x) (hf.sign j x) (hf.sign i _) (hf.sign j _)
    ((masks_iff (hf.sign i x) (hf.sign j x) (hf.sign i _) (hf.sign j _)).mp (hf.masks _ _ hij x))

theorem Hyp.splitAt (hf : Hyp h u) (i j : Fin 4) (hij : i.val / 2 = j.val / 2) (x : G) :
    SplitAt h (keep (u i) (u j)) (drop (u i) (u j)) x :=
  splitAt_of_iff (hf.sign i) (hf.cut_eq i j hij x)

theorem Hyp.cutAt (hf : Hyp h u) (hu : CommonCut u) (x : G) :
    CutAt h (drop (u 0) (u 1)) (keep (u 0) (u 1))
      (keep (u 2) (u 3)) (drop (u 2) (u 3)) x := by
  have h₁ := hf.cut_eq 0 1 (by decide) x
  have h₂ := hf.cut_eq 2 3 (by decide) x
  have h₃ := eq_iff_prod (hf.sign 0 x) (hf.sign 1 x) (hf.sign 2 x) (hf.sign 3 x) (hu x)
  by_cases e : u 0 x = u 1 x
  · left
    simp only [OnAt, OffAt, keep, drop, ite_eq_left e, ite_eq_left (h₁.mp e),
      ite_eq_left (h₃.mp e), ite_eq_left (h₂.mp (h₃.mp e))]
    exact ⟨⟨trivial,trivial⟩,⟨hf.sign _ _,hf.sign _ _⟩,⟨hf.sign _ _,hf.sign _ _⟩,trivial,trivial⟩
  · right
    simp only [OnAt, OffAt, keep, drop, ite_eq_right e, ite_eq_right (mt h₁.mpr e),
      ite_eq_right (mt h₃.mpr e), ite_eq_right (mt h₂.mpr (mt h₃.mpr e))]
    exact ⟨⟨hf.sign _ _,hf.sign _ _⟩,⟨trivial,trivial⟩,⟨trivial,trivial⟩,hf.sign _ _,hf.sign _ _⟩

set_option maxHeartbeats 1300000 in
omit [Fintype G] [Fintype H] in
theorem sign_yang {a b c d : G → ℤ} {e f g l : H → ℤ} {k : H} {x : G} {y : H}
    (ha : SplitAt h a c x) (hb : SplitAt h b d x) (he : CutAt k e f g l y) (i : Fin 4) :
    IsSign (yang h k a b c d e f g l i (x,y)) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases ha with ⟨⟨a₁,a₂⟩,⟨c₁,c₂⟩⟩ | ⟨⟨a₁,a₂⟩,⟨c₁,c₂⟩⟩ <;>
    rcases hb with ⟨⟨b₁,b₂⟩,⟨d₁,d₂⟩⟩ | ⟨⟨b₁,b₂⟩,⟨d₁,d₂⟩⟩ <;>
    rcases he with ⟨⟨e₁,e₂⟩,⟨f₁,f₂⟩,⟨g₁,g₂⟩,⟨l₁,l₂⟩⟩ | ⟨⟨e₁,e₂⟩,⟨f₁,f₂⟩,⟨g₁,g₂⟩,⟨l₁,l₂⟩⟩ <;>
    simp [yang, box, reflected, *] <;>
    first | exact IsSign.mul (by assumption) (by assumption)
          | exact IsSign.neg (IsSign.mul (by assumption) (by assumption))

theorem cut_corr (a b : G → ℤ) (ha : ∀ x, IsSign (a x)) (hb : ∀ x, IsSign (b x)) (x : G) :
    2 * (corr (keep a b) (keep a b) x + corr (drop a b) (drop a b) x) =
      corr a a x + corr b b x := by
  have prod (p q r s : ℤ) (hp : IsSign p) (hq : IsSign q) (hr : IsSign r) (hs : IsSign s) :
      2 * ((if p=q then p else 0) * (if r=s then r else 0) +
        (if p=q then 0 else p) * (if r=s then 0 else r)) = p*r+q*s := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> decide
  simp only [corr, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun y => prod _ _ _ _ (ha y) (hb y) (ha _) (hb _)

/-- No assumption on the two input lengths, in particular no coprimality. -/
def compose (h : G) (k : H) (u : Fin 4 → G → ℤ) (v : Fin 4 → H → ℤ) :
    Fin 4 → G × H → ℤ :=
  yang h k (keep (u 0) (u 1)) (keep (u 2) (u 3)) (drop (u 0) (u 1)) (drop (u 2) (u 3))
    (drop (v 0) (v 1)) (keep (v 0) (v 1)) (keep (v 2) (v 3)) (drop (v 2) (v 3))

variable {v : Fin 4 → H → ℤ} {k : H}

/-- Multiplication of the correlation sums, even away from complementarity. -/
theorem compose_total (hu : Signs u) (hv : Signs v) (h : G) (k : H) (x : G) (y : H) :
    4 * total (compose h k u v) (x,y) = total u x * total v y := by
  rw [compose, yang_total, total_four, total_four]
  have h₁ := cut_corr (u 0) (u 1) (hu 0) (hu 1) x
  have h₂ := cut_corr (u 2) (u 3) (hu 2) (hu 3) x
  have h₃ := cut_corr (v 0) (v 1) (hv 0) (hv 1) y
  have h₄ := cut_corr (v 2) (v 3) (hv 2) (hv 3) y
  rw [total, total, Fin.sum_univ_four, Fin.sum_univ_four]
  rw [add_assoc (_ + _) (corr (u 2) (u 2) x) _, add_assoc (_ + _) (corr (v 2) (v 2) y) _,
    ← h₁, ← h₂, ← h₃, ← h₄]
  ring

/-- A periodic product with one common cut. -/
theorem compose_complementary (hu : Hyp h u) (hv : Hyp k v) (hc : CommonCut v) :
    Complementary (compose h k u v) := by
  constructor
  · intro i xy
    exact sign_yang (hu.splitAt 0 1 (by decide) xy.1) (hu.splitAt 2 3 (by decide) xy.1)
      (hv.cutAt hc xy.2) i
  · rintro ⟨x,y⟩ hd
    have eq := compose_total hu.sign hv.sign h k x y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun he => hd (Prod.ext hx he)
      rw [hv.complementary.zero y hy, mul_zero] at eq
      omega
    · rw [hu.complementary.zero x hx, zero_mul] at eq
      omega

/-- The two factors produce a single factor of four at the output. -/
theorem product_order (hu : Hyp h u) (hv : Hyp k v) (hc : CommonCut v) :
    HasHadamard (4 * (Fintype.card G * Fintype.card H)) := by
  simpa only [Fintype.card_prod] using goethals_seidel (compose_complementary hu hv hc)

end TwoPair
