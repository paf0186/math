module

public import TwoPair.GoethalsSeidel

/-!
# The Lagrange identity on product groups

We use the four expressions of C. H. Yang in the convention of Munemasa and
Putri, *A matrix approach to the Yang multiplication theorem*, (2)–(3)
(https://arxiv.org/abs/1705.05062). The correlation proof permits any two
centres of reflection. In particular, neither centre needs a half.
-/

@[expose] public section

namespace TwoPair

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def reflected (h : G) (u : G → ℤ) (x : G) : ℤ := u (h-x)

def box (a : G → ℤ) (b : H → ℤ) (x : G × H) := a x.1 * b x.2

/-- Yang's four terms evaluated on separate factors. -/
def yang (h : G) (k : H) (a b c d : G → ℤ) (e f g l : H → ℤ) :
    Fin 4 → G × H → ℤ :=
  ![box a (reflected k f) + box c g - box (reflected h b) e + box d l,
    box b (reflected k f) + box d (reflected k g) + box (reflected h a) e - box c (reflected k l),
    box a (reflected k g) - box c f - box b l - box (reflected h d) e,
    box b g - box d f + box a (reflected k l) + box (reflected h c) e]

variable [Fintype G] [Fintype H]

theorem corr_add_left (a b c : G → ℤ) (x : G) :
    corr (a+b) c x = corr a c x + corr b c x := by
  simp [corr, add_mul, Finset.sum_add_distrib]

theorem corr_add_right (a b c : G → ℤ) (x : G) :
    corr a (b+c) x = corr a b x + corr a c x := by
  simp [corr, mul_add, Finset.sum_add_distrib]

theorem corr_sub_left (a b c : G → ℤ) (x : G) :
    corr (a-b) c x = corr a c x - corr b c x := by
  simp [corr, sub_mul, Finset.sum_sub_distrib]

theorem corr_sub_right (a b c : G → ℤ) (x : G) :
    corr a (b-c) x = corr a b x - corr a c x := by
  simp [corr, mul_sub, Finset.sum_sub_distrib]

theorem corr_box (a b : G → ℤ) (f g : H → ℤ) (x : G) (y : H) :
    corr (box a f) (box b g) (x,y) = corr a b x * corr f g y := by
  simp only [corr, box, Fintype.sum_prod_type, Prod.fst_add, Prod.snd_add, Finset.sum_mul_sum]
  exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => mul_mul_mul_comm _ _ _ _

theorem corr_reflected (a b : G → ℤ) (h x : G) :
    corr (reflected h a) (reflected h b) x = corr b a x := by
  refine Fintype.sum_equiv (Equiv.subLeft (h-x)) _ _ ?_
  intro y
  simp only [reflected, Equiv.subLeft_apply]
  rw [show h-x-y+x = h-y by abel, show h-x-y = h-(y+x) by abel, mul_comm]

theorem corr_reflected_left (a b : G → ℤ) (h x : G) :
    corr (reflected h a) b x = corr (reflected h b) a x := by
  have e : reflected h (reflected h b) = b := by ext; simp [reflected]
  rw [← corr_reflected a (reflected h b) h x, e]

theorem corr_reflected_right (a b : G → ℤ) (h x : G) :
    corr a (reflected h b) x = corr b (reflected h a) x := by
  have e : reflected h (reflected h a) = a := by ext; simp [reflected]
  rw [← corr_reflected (reflected h a) b h x, e]

theorem total_four (a b c d : G → ℤ) (x : G) :
    total ![a,b,c,d] x = corr a a x + corr b b x + corr c c x + corr d d x := by
  rw [total, Fin.sum_univ_four]
  rfl

set_option maxHeartbeats 1200000 in
/-- The four-output correlation at each shift is a product of the two input sums. -/
theorem yang_total (h : G) (k : H) (a b c d : G → ℤ) (e f g l : H → ℤ) (x : G) (y : H) :
    total (yang h k a b c d e f g l) (x,y) =
      total ![a,b,c,d] x * total ![e,f,g,l] y := by
  simp only [yang, total_four, corr_add_left, corr_add_right, corr_sub_left, corr_sub_right,
    corr_box, corr_reflected]
  simp only [corr_reflected_left, corr_reflected_right]
  ring

end TwoPair
