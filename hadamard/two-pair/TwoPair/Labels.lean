module

public import TwoPair.ModEight
public import TwoPair.Product

/-!
# Building words from binary labels

An orientation chooses one member of each nontrivial reflection orbit. Once
the mask and the within-pair product are known, just one bit per pair and
orbit is free. Here the two seed functions record that choice on both ends
of each orbit and are therefore symmetric.
-/

@[expose] public section

namespace TwoPair.Bin

variable {G : Type} [AddCommGroup G]

/-- Exactly one member of each pair of nonzero opposite points is chosen. -/
structure Orientation (c : G → Bit) : Prop where
  origin : c 0 = 0
  opposite (x : G) : x ≠ 0 → c x + c (-x) = 1

/-- A fully specified first negative indicator of a pair. -/
def orient (c a u : G → Bit) : G → Bit := u + c*a

theorem Orientation.mirror {c a u : G → Bit} (hc : Orientation c)
    (ha : Label a) (hu : Label u) :
    orient c a u + rev (orient c a u) = a := by
  funext x
  by_cases h : x = 0
  · simp [orient, rev, h, ha.zero, hu.zero]
  simp only [orient, rev, Pi.add_apply, Pi.mul_apply, ha.symm, hu.symm]
  rw [add_add_add_comm, twice, zero_add, ← add_mul, hc.opposite x h, one_mul]

/-- A pair of free seed functions, a mask per pair and a product per pair. -/
def build (c a b s t u v : G → Bit) : Words G :=
  ![orient c a u, orient c a u + s, orient c b v, orient c b v + t]

variable {c a b s t u v : G → Bit}

theorem build_A (hc : Orientation c) (ha : Label a) (hu : Label u) :
    A (build c a b s t u v) = a := hc.mirror ha hu

theorem build_B (hc : Orientation c) (hb : Label b) (hv : Label v) :
    B (build c a b s t u v) = b := hc.mirror hb hv

omit [AddCommGroup G] in
theorem build_S : S (build c a b s t u v) = s := by
  change orient c a u + (orient c a u + s) = s
  rw [← add_assoc, add_twice, zero_add]

omit [AddCommGroup G] in
theorem build_T : T (build c a b s t u v) = t := by
  change orient c b v + (orient c b v + t) = t
  rw [← add_assoc, add_twice, zero_add]

theorem build_paired (hc : Orientation c) (hs : Label s) (ht : Label t)
    (hu : Label u) (hv : Label v) : Paired (build c a b s t u v) := by
  refine ⟨?_, by rwa [build_S], by rwa [build_T]⟩
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [build, orient, hc.origin, hu.zero, hv.zero, hs.zero, ht.zero]

def seed (c w : G → Bit) : G → Bit := w + c*(w + rev w)

theorem Orientation.seed_label (hc : Orientation c) {w : G → Bit} (h0 : w 0 = 0) :
    Label (seed c w) := by
  refine ⟨by simp [seed, h0, hc.origin], ?_⟩
  intro x
  by_cases h : x = 0
  · simp [h]
  have e : c (-x) = 1+c x := by
    rw [← hc.opposite x h, add_comm (c x), add_assoc, twice, add_zero]
  simp only [seed, rev, Pi.add_apply, Pi.mul_apply, neg_neg, e]
  rw [add_comm (w (-x)) (w x), add_mul, one_mul,
    ← add_assoc, add_comm (w x) (w (-x)), ← add_assoc, twice, zero_add]

theorem orient_seed (c w : G → Bit) :
    orient c (w + rev w) (seed c w) = w := by
  unfold orient seed
  rw [add_assoc, add_twice, add_zero]

/-- Completeness of the construction with no assumption on correlations. -/
theorem reconstruct (c : G → Bit) (X : Words G) :
    build c (A X) (B X) (S X) (T X) (seed c (X 0)) (seed c (X 2)) = X := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [build, A, B, S, T, orient_seed, ← add_assoc, add_twice]

variable [Fintype G] [DecidableEq G]

theorem build_mod8 (ho : Odd (Fintype.card G)) (hc : Orientation c)
    (ha : Label a) (hb : Label b) (hs : Label s) (ht : Label t) (hu : Label u) (hv : Label v) :
    ModOK (signs (build c a b s t u v)) 8 ↔ det s t a b = E := by
  rw [mod8_iff (build_paired hc hs ht hu hv) ho, build_S, build_T,
    build_A hc ha hu, build_B hc hb hv]

omit [DecidableEq G] in
/-- A choice of orientations is always possible in odd order. -/
theorem orientation_exists (ho : Odd (Fintype.card G)) : ∃ c : G → Bit, Orientation c := by
  let i := Fintype.equivFin G
  refine ⟨fun x => if i x < i (-x) then 1 else 0, by simp, ?_⟩
  intro x hx
  have h : i x ≠ i (-x) := fun he => hx (no_fixed ho (i.injective he.symm))
  simp only [neg_neg]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, not_lt.mpr hlt.le]
  · simp [hgt, not_lt.mpr hgt.le]

end TwoPair.Bin
