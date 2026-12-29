module

public import TwoPair.Fold

/-!
# Multiplication with a bordered first factor

The first input has correlation sum -4 away from the origin. The second
is complementary with equal products in its two pairs. The result has
order 4(|G|+1)|H| on an explicitly bordered product array.
-/

@[expose] public section

namespace TwoPair

open Finset Border

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {h : G} {k : H} {u : Fin 4 → G → ℤ} {v : Fin 4 → H → ℤ}

omit [AddCommGroup G] in
theorem doubled_split {a b : G → ℤ} (ha : ∀ x, IsSign (a x)) (hb : ∀ x, IsSign (b x)) (x : G) :
    2 * keep a b x = a x+b x ∧ 2 * drop a b x = a x-b x := by
  unfold keep drop
  rcases ha x with e | e <;> rcases hb x with p | p <;> rw [e,p] <;> decide

namespace Border

/-- Twice the folded Yang combination, linear in its first vector. -/
def doubled (s : Vec) (k : H) (v : Fin 4 → H → ℤ) : Fin 4 → H → ℤ :=
  let a := s 0+s 1
  let b := s 2+s 3
  let c := s 0-s 1
  let d := s 2-s 3
  let e := drop (v 0) (v 1)
  let f := keep (v 0) (v 1)
  let g := keep (v 2) (v 3)
  let l := drop (v 2) (v 3)
  ![fun y => a*f (k-y) + c*g y - b*e y + d*l y,
    fun y => b*f (k-y) + d*g (k-y) + a*e y - c*l (k-y),
    fun y => a*g (k-y) - c*f y - b*l y - d*e y,
    fun y => b*g y - d*f y + a*l (k-y) + c*e y]

theorem doubled_add (w z : Vec) (k : H) (v : Fin 4 → H → ℤ) (i : Fin 4) (y : H) :
    doubled (w+z) k v i y = doubled w k v i y + doubled z k v i y := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> simp [doubled] <;> ring

variable [Fintype G]

theorem sum_reflect (h : G) (a : G → ℤ) : ∑ x, a (h-x) = ∑ x, a x :=
  Equiv.sum_comp (Equiv.subLeft h) a

omit [AddCommGroup G] in
theorem doubled_keep (hu : Signs u) (i j : Fin 4) :
    2 * (∑ x, keep (u i) (u j) x) = sums u i+sums u j := by
  rw [mul_sum,sums,sums,← sum_add_distrib]
  exact Fintype.sum_congr _ _ fun x => (doubled_split (hu i) (hu j) x).1

omit [AddCommGroup G] in
theorem doubled_drop (hu : Signs u) (i j : Fin 4) :
    2 * (∑ x, drop (u i) (u j) x) = sums u i-sums u j := by
  rw [mul_sum,sums,sums,← sum_sub_distrib]
  exact Fintype.sum_congr _ _ fun x => (doubled_split (hu i) (hu j) x).2

theorem doubled_fold (hu : Signs u) (h : G) (k : H) (v : Fin 4 → H → ℤ)
    (i : Fin 4) (y : H) :
    2 * fold (compose h k u v) i y = doubled (sums u) k v i y := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [fold,compose,yang,box,reflected,doubled,sum_add_distrib,sum_sub_distrib,
      ← sum_mul,sum_reflect,mul_add,mul_sub,← mul_assoc,doubled_keep hu,doubled_drop hu]

def point (w : Vec) : Fin 4 → ZMod 1 → ℤ := fun i _ => w i

def small (w : Vec) (k : H) (v : Fin 4 → H → ℤ) :=
  fold (compose 0 k (point w) v)

theorem point_hyp {w : Vec} (hw : SignVec w) : Hyp 0 (point w) := by
  refine ⟨fun i _ => hw i, fun d hd => (hd (Subsingleton.elim _ _)).elim,?_⟩
  intro i j _ x
  exact (hw i).sq.trans (hw j).sq.symm

theorem doubled_small {w : Vec} (hw : SignVec w) (k : H) (v : Fin 4 → H → ℤ)
    (i : Fin 4) (y : H) : 2 * small w k v i y = doubled w k v i y := by
  have he : sums (point w) = w := by funext q; simp [sums,point]
  rw [small,doubled_fold (point_hyp hw).sign,he]

variable [Fintype H]

theorem small_complementary {w : Vec} (hw : SignVec w) (hv : Hyp k v) (hc : CommonCut v) :
    Complementary (small w k v) := by
  let z := compose 0 k (point w) v
  have hz : Complementary z := compose_complementary (point_hyp hw) hv hc
  have h0 : small w k v = fun i y => z i (0,y) := by
    funext i y
    change (∑ x : ZMod 1, z i (x,y)) = _
    rw [Fintype.sum_unique]
    rfl
  rw [h0]
  refine ⟨fun i y => hz.sign i (0,y),fun d hd => ?_⟩
  have he := hz.zero (0,d) (by simp [hd])
  let e : H ≃ ZMod 1 × H :=
    ⟨fun y => (0,y),Prod.snd,fun _ => rfl,fun y => Prod.ext (Subsingleton.elim _ _) rfl⟩
  refine Eq.trans ?_ he
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_equiv e _ _ ?_
  intro y
  change z i (0,y) * z i (0,y+d) = z i (0,y) * z i (0+0,y+d)
  rw [zero_add]

theorem as_sum (hu : Defect u) (hv : Hyp k v) (hc : CommonCut v) (h : G) :
    Signs (fold (compose h k u v)) ∨ ∃ a b,
      Complementary a ∧ Complementary b ∧ fold (compose h k u v) = a+b := by
  rcases hu.split with hw | ⟨w,z,hw,hz,he⟩
  · left
    have eq : fold (compose h k u v) = small (sums u) k v := by
      funext i y
      apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      rw [doubled_fold hu.sign,doubled_small hw]
    rw [eq]
    exact (small_complementary hw hv hc).sign
  · refine .inr ⟨_,_,small_complementary hw hv hc,small_complementary hz hv hc,?_⟩
    funext i y
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    rw [doubled_fold hu.sign,he,doubled_add,Pi.add_apply,Pi.add_apply,mul_add,
      doubled_small hw,doubled_small hz]

theorem product_axis [DecidableEq G] [DecidableEq H] (hu : Defect u)
    (hv : Complementary v) (h : G) (k : H) : Axis (compose h k u v) := by
  intro d e
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  rw [compose_total hu.sign hv.sign,hu.total]
  by_cases he : e=0
  · rw [he,Signs.total_zero hv.sign,ite_eq_left rfl]
    split <;> push_cast <;> ring
  rw [hv.zero _ he,ite_eq_right he,mul_zero,mul_zero]

end Border

variable [Fintype G] [Fintype H]

theorem DefectPaired.splitAt (hu : DefectPaired h u) (i j : Fin 4)
    (hij : i.val / 2 = j.val / 2) (x : G) :
    SplitAt h (keep (u i) (u j)) (drop (u i) (u j)) x := by
  apply splitAt_of_iff (hu.sign i)
  exact eq_iff_prod (hu.sign i _) (hu.sign j _) (hu.sign i _) (hu.sign j _)
    ((masks_iff (hu.sign i _) (hu.sign j _) (hu.sign i _) (hu.sign j _)).mp (hu.masks _ _ hij x))

/-- Border the product on the defective axis only. -/
theorem bordered_product (hu : DefectPaired h u) (hv : Hyp k v) (hc : CommonCut v) :
    HasHadamard (4*(Fintype.card G+1)*Fintype.card H) := by
  classical
  refine axis_order ?_ (product_axis hu.toDefect hv.complementary h k)
    (as_sum hu.toDefect hv hc h)
  intro i xy
  exact sign_yang (hu.splitAt 0 1 (by decide) xy.1) (hu.splitAt 2 3 (by decide) xy.1)
    (hv.cutAt hc xy.2) i

end TwoPair
