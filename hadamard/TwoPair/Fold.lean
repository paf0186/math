module

public import TwoPair.BlockSums

/-!
# A border on one axis of a Goethals–Seidel construction

Collapse the first coordinate by summation. If the four resulting words
are signs, or a sum of two complementary sign quadruples, they provide
the border. The correlation condition is the exact tensor defect.
-/

@[expose] public section

namespace TwoPair

open Finset Border

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

namespace GS

def move (c : Cell) (x y : G) : G :=
  let w := orient c.rev y-x
  if c.a = c.c then w else -w

def matrix (f : Fin 4 → G → ℤ) : Border.Array (Fin 4 × G) :=
  fun i j => let c := table i.1 j.1
             c.a * f c.e (move c i.2 j.2)

theorem matrix_add (f g : Fin 4 → G → ℤ) : matrix (f+g) = matrix f + matrix g := by
  funext i j
  simp [matrix,mul_add]

theorem signed {f : Fin 4 → G → ℤ} (hf : Signs f) : Signed (matrix f) :=
  fun i j => IsSign.mul (cert.valid i.1 j.1).2.1 (hf _ _)

private theorem eval_cell {f : Fin 4 → G → ℤ} (hs : Signs f) (c : Cell) (hc : c.Valid)
    (he : c.e = c.o) (w : G) :
    (∑ p, c.coeff p * channel 0 f p w) =
      c.a * f c.e (if c.a = c.c then w else -w) := by
  have ce (l : Fin 4) : c.coeff (Fin.castAdd 4 l) = if l=c.e then c.a else 0 := by
    change (if l.val = c.e.val then c.a else if l.val = c.o.val + 4 then c.c else 0) = _
    simp only [ite_eq_right (show l.val ≠ c.o.val+4 by omega),Fin.ext_iff]
  have co (l : Fin 4) : c.coeff (Fin.natAdd 4 l) = if l=c.e then c.c else 0 := by
    change (if 4 + l.val = c.e.val then c.a else if 4 + l.val = c.o.val + 4 then c.c else 0) = _
    simp only [← he, Nat.add_comm 4 l.val,ite_eq_right (show l.val+4 ≠ c.e.val by omega),
      Nat.add_right_cancel_iff,Fin.ext_iff]
  have si : ∀ l : Fin 4, source (Fin.castAdd 4 l) = l := by decide
  have sj : ∀ l : Fin 4, source (Fin.natAdd 4 l) = l := by decide
  have pi : ∀ l : Fin 4, eps (Fin.castAdd 4 l) = 1 := by decide
  have pj : ∀ l : Fin 4, eps (Fin.natAdd 4 l) = -1 := by decide
  rw [Fin.sum_univ_add (a := 4) (b := 4)]
  simp only [ce,co,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,channel,si,sj,pi,pj,zero_sub]
  rcases hc.2.1 with h₁|h₁ <;> rcases hc.2.2 with h₂|h₂ <;>
    rcases hs c.e w with h₃|h₃ <;> rcases hs c.e (-w) with h₄|h₄ <;>
    simp [h₁,h₂,h₃,h₄]

theorem matrix_entry {f : Fin 4 → G → ℤ} (hs : Signs f) (i j : Fin 4 × G) :
    matrix f i j = assemble table (channel 0 f) i j :=
  (eval_cell hs (table i.1 j.1) (cert.valid _ _) (matched _ _) _).symm

theorem gram [Fintype G] {f : Fin 4 → G → ℤ} (hs : Signs f) (i j : Fin 4) (x z : G) :
    dot (matrix f) (matrix f) (i,x) (j,z) =
      if i=j then total f (x-z) else 0 := by
  simp only [dot,matrix_entry hs,sign_row_inner cert hs,one_mul]

theorem orth [Fintype G] [DecidableEq G] {f : Fin 4 → G → ℤ} (hf : Complementary f) :
    Orth (matrix f) := by
  rintro ⟨i,x⟩ ⟨j,z⟩
  rw [gram hf.sign]
  by_cases h : x=z
  · simp [h,Signs.total_zero hf.sign]
  simp [h,hf.zero (x-z) (sub_ne_zero.mpr h)]

theorem move_prod (c : Cell) (x y : G) (b e : H) :
    move c (x,b) (y,e) = (move c x y,move c b e) := by
  cases he : c.rev <;> by_cases ha : c.a = c.c <;> simp [move,orient,he,ha]

theorem row [Fintype G] (a : G → ℤ) (c : Cell) (x : G) :
    ∑ y, a (move c x y) = ∑ y, a y := by
  unfold move
  by_cases h : c.a = c.c
  · simp only [ite_eq_left h]
    exact orients_sum a _ _
  simp only [ite_eq_right h]
  exact (orients_sum (fun y => a (-y)) c.rev x).trans (Equiv.sum_comp (Equiv.neg G) a)

theorem col [Fintype G] (a : G → ℤ) (c : Cell) (y : G) :
    ∑ x, a (move c x y) = ∑ x, a x := by
  unfold move
  by_cases h : c.a = c.c
  · simp only [ite_eq_left h]
    exact Equiv.sum_comp (Equiv.subLeft _) a
  simp only [ite_eq_right h]
  exact Equiv.sum_comp ((Equiv.subLeft _).trans (Equiv.neg G)) a

end GS

namespace Border

def layers (f : Fin 4 → G × H → ℤ) : Blocks (Fin 4 × H) G :=
  fun i j x y => GS.matrix f (i.1,x,i.2) (j.1,y,j.2)

variable [Fintype G]
def fold (f : Fin 4 → G × H → ℤ) (i : Fin 4) (b : H) := ∑ x, f i (x,b)

theorem layers_sum (f : Fin 4 → G × H → ℤ) (i j : Fin 4 × H) (x : G) :
    ∑ y, layers f i j x y = GS.matrix (fold f) i j := by
  simp only [layers,GS.matrix,GS.move_prod,← mul_sum,fold]
  congr 1
  exact GS.row (fun t => f _ (t,_)) _ x

theorem layers_col (f : Fin 4 → G × H → ℤ) (i j : Fin 4 × H) (y : G) :
    ∑ x, layers f i j x y = GS.matrix (fold f) i j := by
  simp only [layers,GS.matrix,GS.move_prod,← mul_sum,fold]
  congr 1
  exact GS.col (fun t => f _ (t,_)) _ y

variable [Fintype H] [DecidableEq G] [DecidableEq H]

def Axis (f : Fin 4 → G × H → ℤ) := ∀ d e,
    total f (d,e) = if e=0 then
      4*(Fintype.card H : ℤ)*((if d=0 then Fintype.card G+1 else 0)-1) else 0

theorem layers_core {f : Fin 4 → G × H → ℤ} (hs : Signs f) (h : Axis f) :
    Core (layers f) (GS.matrix (fold f)) := by
  refine ⟨fun i j x y => GS.signed hs _ _, layers_sum f, ?_⟩
  rintro ⟨i,b⟩ ⟨k,c⟩ x z
  have hg := GS.gram hs i k (x,b) (z,c)
  rw [dot] at hg
  unfold Axis at h
  simp only [Fintype.sum_prod_type,Prod.mk_sub_mk,h] at hg
  simp only [Fintype.sum_prod_type,layers,Prod.mk.injEq,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat]
  conv_lhs => arg 2; ext j; rw [sum_comm]
  rw [hg]
  by_cases hi : i=k <;> by_cases hb : b=c <;> by_cases hx : x=z <;>
    simp [hi,hb,hx,sub_eq_zero]
  ring

theorem axis_order {f : Fin 4 → G × H → ℤ} (hs : Signs f) (h : Axis f)
    (hc : Signs (fold f) ∨ ∃ u v, Complementary u ∧ Complementary v ∧ fold f = u+v) :
    HasHadamard (4*(Fintype.card G+1)*Fintype.card H) := by
  have he : 4*(Fintype.card G+1)*Fintype.card H =
      Fintype.card (Fin 4 × H)*(Fintype.card G+1) := by simp; ring
  rw [he]
  apply extended_of_sum (layers_core hs h) (layers_col f)
  rcases hc with h₁ | ⟨u,v,hu,hv,h₂⟩
  · exact .inl (GS.signed h₁)
  · exact .inr ⟨_,_,GS.signed hu.sign,GS.orth hu,GS.signed hv.sign,GS.orth hv,
      by rw [h₂,GS.matrix_add]⟩

end Border
end TwoPair
