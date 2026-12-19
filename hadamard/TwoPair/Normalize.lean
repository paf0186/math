module

public import TwoPair.Labels

/-!
# Choosing the origin and signs

Translation centres the reflection on any odd abelian group. Flipping a
whole word preserves its mask and correlations. We use these operations to
give an obstruction to having both a common mask and a constant product.
-/

@[expose] public section

namespace TwoPair

open Bin

variable {G : Type} [AddCommGroup G]

def mask (h : G) (f : G → ℤ) (x : G) : ℤ := f x * f (h-x)
def four (f : Fin 4 → G → ℤ) (x : G) := f 0 x * f 1 x * (f 2 x * f 3 x)
def normalize (z : G) (f : Fin 4 → G → ℤ) (i : Fin 4) (x : G) := f i z * f i (x+z)

theorem IsSign.sq {a : ℤ} (ha : IsSign a) : a * a = 1 := by
  rcases ha with h | h <;> rw [h] <;> decide

theorem IsSign.ne {a : ℤ} (ha : IsSign a) : a ≠ 0 := by
  rcases ha with h | h <;> rw [h] <;> decide

theorem IsSign.mul_iff {a b : ℤ} (ha : IsSign a) : a*b = 1 ↔ a=b := by
  constructor
  · intro he
    rw [← one_mul b, ← ha.sq, mul_assoc, he, mul_one]
  · intro he
    rw [← he, ha.sq]

variable {f : Fin 4 → G → ℤ}

omit [AddCommGroup G] in
theorem Signs.four (hf : Signs f) (x : G) : IsSign (TwoPair.four f x) :=
  .mul (.mul (hf _ _) (hf _ _)) (.mul (hf _ _) (hf _ _))

theorem Signs.mask (hf : Signs f) (h : G) (i : Fin 4) (x : G) :
    IsSign (TwoPair.mask h (f i) x) := .mul (hf _ _) (hf _ _)

theorem Signs.normalize (hf : Signs f) (z : G) : Signs (TwoPair.normalize z f) :=
  fun i x => IsSign.mul (hf i z) (hf i (x+z))

theorem normalize_origin (hf : Signs f) (z : G) (i : Fin 4) :
    normalize z f i 0 = 1 := by rw [normalize, zero_add, IsSign.sq (hf i z)]

theorem normalize_mask (hf : Signs f) (z : G) (i : Fin 4) (x : G) :
    mask 0 (normalize z f i) x = mask (z+z) (f i) (x+z) := by
  unfold mask normalize
  rw [mul_mul_mul_comm, IsSign.sq (hf i z), one_mul, show 0-x+z=z+z-(x+z) by abel]

theorem normalize_four (f : Fin 4 → G → ℤ) (z x : G) :
    four (normalize z f) x = four f z * four f (x+z) := by
  unfold four normalize
  ring

variable [Fintype G]

theorem normalize_total (hf : Signs f) (z d : G) :
    total (normalize z f) d = total f d := by
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_equiv (Equiv.addRight z) _ _ ?_
  intro x
  simp only [normalize]
  rw [mul_mul_mul_comm, IsSign.sq (hf i z), one_mul, add_right_comm x]
  rfl

theorem Hyp.normalize {z : G} (hf : Hyp (z+z) f) : Hyp 0 (TwoPair.normalize z f) := by
  refine ⟨Signs.normalize hf.sign z, fun d hd => ?_, fun i j hij x => ?_⟩
  · exact (normalize_total hf.sign z d).trans (hf.zero _ hd)
  · exact (normalize_mask hf.sign z i x).trans ((hf.masks i j hij (x+z)).trans
      (normalize_mask hf.sign z j x).symm)

theorem centre_exists (ho : Odd (Fintype.card G)) (h : G) : ∃ z : G, h = z+z := by
  obtain ⟨k,hk⟩ := ho
  have hc : Fintype.card G • h = 0 := card_nsmul_eq_zero
  rw [hk, add_smul, one_smul, mul_smul, two_nsmul] at hc
  exact ⟨-(k • h), by rw [← neg_add, eq_neg_iff_add_eq_zero, add_comm, hc]⟩

theorem Hyp.det [DecidableEq G] (hf : Hyp 0 f) (ho : Odd (Fintype.card G))
    (hz : ∀ i, f i 0 = 1) :
    Bin.det (S (bits f)) (T (bits f)) (A (bits f)) (B (bits f)) = E := by
  apply (mod8_iff (paired_bits hf.sign hz hf.masks) ho).mp
  rw [signs_bits hf.sign]
  intro d hd
  rw [hf.complementary.zero _ hd]
  exact dvd_zero _

omit [Fintype G] [AddCommGroup G] in
theorem four_bits (hs : Signs f) (x : G) :
    sgn (V (bits f) x) = four f x := by
  conv_rhs => rw [← signs_bits hs]
  simp only [V, S, T, Pi.add_apply, sgn_add, four, signs]

omit [Fintype G] in
theorem mask_bits (hs : Signs f) (i : Fin 4) (x : G) :
    sgn ((bits f i + rev (bits f i)) x) = mask 0 (f i) x := by
  conv_rhs => rw [← signs_bits hs]
  simp only [Pi.add_apply, sgn_add, rev, mask, zero_sub, signs]

/-- A constant pointwise product and a common reversal mask are incompatible
in nontrivial odd order, even with arbitrary choices of the signs at the origin. -/
theorem Hyp.obstruction [Nontrivial G] {h : G} (hf : Hyp h f)
    (ho : Odd (Fintype.card G))
    (hm : ∀ x, mask h (f 0) x = mask h (f 2) x)
    (hp : ∀ x y, four f x = four f y) : False := by
  classical
  obtain ⟨z,rfl⟩ := centre_exists ho h
  let g := TwoPair.normalize z f
  have hg : Hyp 0 g := hf.normalize
  have ha : A (bits g) = B (bits g) := by
    funext x
    apply sgn_eq_iff.mp
    unfold A B
    rw [mask_bits hg.sign, mask_bits hg.sign]
    unfold g
    rw [normalize_mask hf.sign, normalize_mask hf.sign, hm]
  have hv : S (bits g) + T (bits g) = 0 := by
    funext x
    apply sgn_eq_iff.mp
    change sgn (V (bits g) x) = sgn 0
    rw [four_bits hg.sign, sgn_zero]
    unfold g
    rw [normalize_four, hp (x+z) z, (Signs.four hf.sign z).sq]
  have he := hg.det ho (normalize_origin hf.sign z)
  rw [det_product, hv, ha, add_twice, conv_zero, conv_zero, conv_comm 0, conv_zero,
    add_zero, add_zero] at he
  obtain ⟨x,hx⟩ := exists_ne (0 : G)
  simpa [E,hx] using congrFun he x

end TwoPair
