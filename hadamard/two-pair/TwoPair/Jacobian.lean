module

public import TwoPair.Lift

/-!
# The binary derivative of the correlation test

Modulo two, the signed cut sum depends only on the two binary labels and
the move. The selector and the initial edge signs disappear. The fixed
midpoint term is the Frobenius square.
-/

@[expose] public section

namespace TwoPair.Bin
open Finset

variable {G : Type} [AddCommGroup G]

theorem Label.mul {a b : G → Bit} (ha : Label a) (hb : Label b) : Label (a*b) :=
  ⟨by simp [ha.zero], fun x => by simp [ha.symm,hb.symm]⟩

theorem sgn_cast (x : Bit) : (sgn x : Bit) = 1 := by revert x; decide

def same (a s : G → Bit) (d x : G) : Bit :=
  if a x = a (x+d) ∧ s x = s (x+d) then 1 else 0

theorem weight_cast (c a s p : G → Bit) (d x : G) :
    (weights c a s p d x : Bit) = c (x+(x+d)) * same a s d x := by
  unfold weights active pick edge same
  split <;> simp [sgn_cast]

theorem same_mate {a s : G → Bit} (ha : Label a) (hs : Label s) (d x : G) :
    same a s d (mate d x) = same a s d x := by
  rw [same,mate_end,mate,ha.symm,hs.symm,ha.symm,hs.symm]
  simp [same,eq_comm]

variable [Fintype G] [DecidableEq G]

/-- Squaring a convolution label simply transports it by doubling.
No assumption on the cardinality is needed for the sum formula. -/
theorem conv_sq (u : G → Bit) (d : G) :
    conv u u d = ∑ x, if x+x=d then u x else 0 := by
  let b := fun x => if x+x=d then 0 else u x * u (d-x)
  have hb : ∑ x, b x = 0 := by
    apply sum_involution (fun x _ => d-x) _ _ (by simp) (by simp)
    · intro x _
      have h : d-x+(d-x)=d ↔ x+x=d := by
        rw [← eq_sub_iff_add_eq, sub_sub_cancel, eq_comm, eq_sub_iff_add_eq]
      simp only [b,h,sub_sub_cancel]
      rw [mul_comm (u (d-x)), twice]
    · intro x _ hne e
      have h : x+x=d := (sub_eq_iff_eq_add.mp e).symm
      exact hne (by simp [b,h])
  conv_lhs => rw [← add_zero (conv u u d), ← hb]
  rw [conv, ← sum_add_distrib]
  refine Fintype.sum_congr _ _ fun x => ?_
  by_cases h : x+x=d
  · have hsq (y : Bit) : y*y=y := by revert y; decide
    simp [b,← h,hsq]
  simp [b,h,twice]

/-- The Frobenius square is a permutation in odd order. -/
theorem conv_sq_double (ho : Odd (Fintype.card G)) (u : G → Bit) (x : G) :
    conv u u (x+x) = u x := by
  have h (y : G) : y+y=x+x ↔ y=x := by
    refine ⟨fun he => sub_eq_zero.mp (no_fixed ho ?_), by rintro rfl; rfl⟩
    apply neg_eq_iff_add_eq_zero.mpr
    rw [show y-x+(y-x) = (y+y)-(x+x) by abel, he, sub_self]
  simp [conv_sq,h]

variable {a s c p u : G → Bit}

/-- Transfer the contribution at the second endpoint to the reflected edge. -/
theorem cost_cast_aux (hc : Orientation c) (ha : Label a) (hs : Label s) (hu : Label u)
    (p : G → Bit) (d : G) :
    (cost (weights c a s p d) d u : Bit) =
      ∑ x, E (x+(x+d)) * same a s d x * u x := by
  simp only [cost, Int.cast_sum, Int.cast_mul, ival_cast, weight_cast, toggle,
    mul_add, sum_add_distrib]
  let f x := c (x+(x+d)) * same a s d x * u (x+d)
  have hm : ∑ x, f (mate d x) = ∑ x, f x :=
    (show G ≃ G from ⟨mate d,mate d,mate_mate d,mate_mate d⟩).sum_comp f
  rw [← hm, ← sum_add_distrib]
  refine Fintype.sum_congr _ _ fun x => ?_
  have e (y : G) : c y + c (-y) = E y := by
    by_cases h : y=0
    · simp [h, hc.origin, E]
    rw [hc.opposite _ h,E,ite_eq_right h]
  unfold f
  rw [same_mate ha hs, mate_end, hu.symm, mate,
    show -(x+d)+ -x = -(x+(x+d)) by abel, ← add_mul, ← add_mul, e]

theorem cost_cast (hc : Orientation c) (ha : Label a) (hs : Label s) (hu : Label u)
    (p : G → Bit) (d : G) :
    (cost (weights c a s p d) d u : Bit) =
      conv u u d + ∑ x, same a s d x * u x := by
  rw [cost_cast_aux hc ha hs hu, conv_sq]
  have e := Equiv.sum_comp (Equiv.neg G) (fun x => if x+x=d then u x else (0:Bit))
  rw [← e, ← sum_add_distrib]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [Equiv.neg_apply,hu.symm]
  by_cases h : x+(x+d)=0
  · have hd : -x + -x = d := by
      rw [← neg_add, neg_eq_iff_add_eq_zero, add_assoc, h]
    rw [h, label_E.zero, zero_mul, zero_mul, ite_eq_left hd, same, eq_neg_of_add_eq_zero_right h,
      hs.symm,ha.symm,ite_eq_left ⟨rfl,rfl⟩, one_mul, twice]
  have hd : -x + -x ≠ d := by
    rw [← neg_add, Ne, neg_eq_iff_add_eq_zero, add_assoc]
    exact h
  simp [E,h,hd]

omit [Fintype G] [DecidableEq G] in
theorem same_expand (a s : G → Bit) (d x : G) :
    same a s d x = 1 + (a+s+a*s) x + (a+s+a*s) (x+d) +
      a x * s (x+d) + s x * a (x+d) := by
  simp only [same,Pi.add_apply,Pi.mul_apply]
  generalize a x = A; generalize a (x+d) = B
  generalize s x = C; generalize s (x+d) = D
  revert A B C D
  decide

omit [DecidableEq G] in
theorem conv_as_shift {w : G → Bit} (hw : Label w) (t : G → Bit) (d : G) :
    ∑ x, t (x+d) * w x = conv t w d := by
  rw [conv_comm]
  apply Fintype.sum_equiv (Equiv.neg G)
  intro x
  simp [hw.symm,add_comm,mul_comm]

omit [DecidableEq G] in
theorem sum_same (ho : Odd (Fintype.card G)) (ha : Label a) (hs : Label s) (hu : Label u)
    (d : G) :
    ∑ x, same a s d x * u x =
      conv (a+s+a*s) u d + conv s (a*u) d + conv a (s*u) d := by
  have h := (ha.add hs).add (ha.mul hs)
  have e (x : G) : same a s d x * u x =
      u x + ((a+s+a*s)*u) x + (a+s+a*s) (x+d) * u x +
      s (x+d) * (a*u) x + a (x+d) * (s*u) x := by
    rw [same_expand,Pi.mul_apply _ u,Pi.mul_apply a u,Pi.mul_apply s u]
    ring
  simp only [e,sum_add_distrib,hu.sum ho,(h.mul hu).sum ho,zero_add,
    conv_as_shift hu,conv_as_shift (ha.mul hu),conv_as_shift (hs.mul hu)]

omit [DecidableEq G] in
def slope (a s u : G → Bit) :=
  conv u u + (conv (a+s+a*s) u + conv s (a*u) + conv a (s*u))

/-- Closed convolution formula for the linear map used in the mod-16 test. -/
theorem cost_slope (ho : Odd (Fintype.card G)) (hc : Orientation c)
    (ha : Label a) (hs : Label s) (hu : Label u) (p : G → Bit) (d : G) :
    (cost (weights c a s p d) d u : Bit) = slope a s u d := by
  rw [cost_cast hc ha hs hu p, sum_same ho ha hs hu]
  rfl

end TwoPair.Bin
