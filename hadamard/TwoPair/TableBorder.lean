module

public import TwoPair.Defect
public import TwoPair.Tables

/-!
# Borders on the coupled arrays

Only the even labels contribute to collapsed block sums. Their signs and
orthogonality follow from the same table certificate used without a border.
-/

@[expose] public section

namespace TwoPair

open Finset
variable {n : ℕ} {T : Table n} {t : ℤ}

namespace Border

def evenVec (v : Vec) (p : Fin 8) : ℤ := if p.val < 4 then v (source p) else 0

def collapsed (T : Table n) (v : Vec) : Array (Fin n) :=
  fun i j => ∑ p, (T i j).coeff p * evenVec v p

theorem collapsed_eq (T : Table n) (v : Vec) (i j : Fin n) :
    collapsed T v i j = (T i j).a * v (T i j).e := by
  let c := T i j
  have ce (l : Fin 4) : c.coeff (Fin.castAdd 4 l) = if l = c.e then c.a else 0 := by
    change (if l.val = c.e.val then c.a else if l.val = c.o.val + 4 then c.c else 0) = _
    simp only [ite_eq_right (show l.val ≠ c.o.val + 4 by omega), Fin.ext_iff]
  have ev : ∀ l : Fin 4, evenVec v (Fin.castAdd 4 l) = v l := by
    intro l
    have hs : ∀ i : Fin 4, source (Fin.castAdd 4 i) = i := by decide
    rw [evenVec,ite_eq_left (show (Fin.castAdd 4 l).val < 4 from l.isLt),hs]
  have od (l : Fin 4) : evenVec v (Fin.natAdd 4 l) = 0 := by
    rw [evenVec,ite_eq_right (by simp)]
  change (∑ p, c.coeff p * evenVec v p) = _
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [ce,ev,od,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,sum_const_zero,add_zero]
  rfl

/-- A singleton group isolates the even part of the certified identity. -/
theorem collapsed_gram (ht : Certified T t) (v : Vec) (i k : Fin n) :
    dot (collapsed T v) (collapsed T v) i k = if i=k then t * norm4 v else 0 := by
  let u := fun p (_ : ZMod 1) => evenVec v p
  have hu : Parity 0 u := by
    intro p x
    unfold u evenVec eps
    split <;> simp
  have hg := row_inner ht hu i k 0 0
  have hv : (∑ p, corr (u p) (u p) (0-0)) = norm4 v := by
    simp only [corr,u,Fintype.sum_unique]
    rw [Fin.sum_univ_eight,norm4,Fin.sum_univ_four]
    change v 0*v 0+v 1*v 1+v 2*v 2+v 3*v 3+0*0+0*0+0*0+0*0 = _
    ring
  rw [hv,Fintype.sum_prod_type] at hg
  simp only [Fintype.sum_unique] at hg
  exact hg

theorem collapsed_frame (ht : Certified T t) (hn : (n : ℤ)=4*t) :
    Frame (collapsed T) := by
  constructor
  · intro v hv i j
    rw [collapsed_eq]
    exact IsSign.mul (ht.valid _ _).2.1 (hv _)
  · intro v hv i k
    rw [collapsed_gram ht,hv,Fintype.card_fin,hn,mul_comm]
  · intro u l i j
    simp only [collapsed_eq, Pi.add_apply,mul_add]

variable {G : Type} [AddCommGroup G] [Fintype G]
  {f : Fin 4 → G → ℤ} {h : G}

omit [Fintype G] in
theorem twice_channel (hs : Signs f) (h : G) (p : Fin 8) (x : G) :
    2 * channel h f p x = f (source p) x + eps p * f (source p) (h-x) := by
  unfold channel
  have he : eps p = 1 ∨ eps p = -1 := by unfold eps; split <;> simp
  rcases hs (source p) x with h₁|h₁ <;> rcases hs (source p) (h-x) with h₂|h₂ <;>
    rcases he with h₃|h₃ <;> rw [h₁,h₂,h₃] <;> decide

theorem sum_channel (hs : Signs f) (h : G) (p : Fin 8) :
    (∑ y, channel h f p y) = evenVec (sums f) p := by
  have eq : 2 * (∑ y, channel h f p y) = sums f (source p) + eps p * sums f (source p) := by
    rw [mul_sum]
    simp only [twice_channel hs,sum_add_distrib,← mul_sum]
    have her : (∑ y, f (source p) (h-y)) = sums f (source p) :=
      Equiv.sum_comp (Equiv.subLeft h) (f (source p))
    rw [her]
    rfl
  unfold evenVec
  unfold eps at eq
  split <;> split at eq <;> omega

theorem orients_sum (w : G → ℤ) (r : Bool) (x : G) :
    (∑ y, w (TwoPair.orient r y-x)) = ∑ y, w y := by
  cases r
  · exact Equiv.sum_comp (Equiv.subRight x) w
  · exact Equiv.sum_comp ((Equiv.neg G).trans (Equiv.subRight x)) w

def developed (T : Table n) (h : G) (f : Fin 4 → G → ℤ) : Blocks (Fin n) G :=
  fun i j x y => assemble T (channel h f) (i,x) (j,y)

theorem developed_sum (T : Table n) (hs : Signs f) (h : G) (i j : Fin n) (x : G) :
    (∑ y, developed T h f i j x y) = collapsed T (sums f) i j := by
  simp only [developed,assemble,Matrix.of_apply,collapsed]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro p
  rw [← mul_sum,orients_sum,sum_channel hs]

omit [Fintype G] in
theorem developed_sign (ht : Certified T t) (hs : Signs f) (hc : Compatible T h f)
    (i j : Fin n) (x y : G) : IsSign (developed T h f i j x y) :=
  (cell_sign_iff_mask hs h (T i j) (ht.valid _ _) _).mpr (hc _ _ _)

theorem developed_gram (ht : Certified T t) (hs : Signs f) (h : G) (i k : Fin n) (x z : G) :
    (∑ j, ∑ y, developed T h f i j x y * developed T h f k j z y) =
      if i=k then t * total f (x-z) else 0 := by
  simpa only [Fintype.sum_prod_type,developed] using sign_row_inner ht hs h i k x z

theorem developed_core [DecidableEq G] (ht : Certified T t) (hn : (n : ℤ)=4*t)
    (hf : Defect f) (hc : Compatible T h f) :
    Core (developed T h f) (collapsed T (sums f)) := by
  refine ⟨developed_sign ht hf.sign hc,developed_sum _ hf.sign h,?_⟩
  intro i k x z
  rw [developed_gram ht hf.sign,hf.total,Fintype.card_fin,hn]
  by_cases e : i=k <;> by_cases p : x=z <;> simp [e,p,sub_eq_zero] <;> ring

end Border

open Border

variable {G : Type} [AddCommGroup G] [Fintype G] {h : G} {f : Fin 4 → G → ℤ}

theorem table_border [NeZero n] (ht : Certified T t) (hn : (n : ℤ)=4*t)
    (hf : Defect f) (hc : Compatible T h f) : HasHadamard (n*(Fintype.card G+1)) := by
  classical
  obtain ⟨U,L,hb⟩ := (collapsed_frame ht hn).cap hf
  simpa only [Fintype.card_fin] using extend_order (developed_core ht hn hf hc) hb

theorem DefectPaired.compatible (hf : DefectPaired h f) (ht : Certified T t) :
    Compatible T h f := fun i j => hf.masks _ _ (ht.valid i j).1

theorem bordered_gs (hf : Defect f) : HasHadamard (4*(Fintype.card G+1)) := by
  apply table_border GS.cert (by decide) hf (h:=0)
  intro i j x
  rw [GS.matched]

/-- Both arrays admit the same border, for either parity of the length. -/
theorem two_pair_border (hf : DefectPaired h f) :
    HasHadamard (20*(Fintype.card G+1)) ∧ HasHadamard (28*(Fintype.card G+1)) :=
  ⟨table_border cert5 (by decide) hf.toDefect (hf.compatible cert5),
   table_border cert7 (by decide) hf.toDefect (hf.compatible cert7)⟩

end TwoPair
