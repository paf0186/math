module

public import Levels.Matching
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Orthogonal complementary arrays and their chosen rows. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
abbrev Idx (q : Nat) := Fin (2*q)
abbrev Vec (q : Nat) := Idx q -> Int
abbrev Sq (q : Nat) := Mat (2*q)
abbrev Both (q : Nat) := Sum (Idx q) (Idx q)
abbrev Word (q : Nat) := Both q -> Int
abbrev a (q : Nat) := (q : Int) - 1
abbrev b (q : Nat) := (q : Int) + 1

variable {q : Nat} {c d x y : Vec q}

def Sign (z : Int) := Or (z = 1) (z = -1)
def Signs {I : Type} (x : I -> Int) := forall i, Sign (x i)
def join (c d : Vec q) : Word q := Sum.elim (c+d) (c-d)

theorem join_dot (c d x y : Vec q) :
    dotProduct (join c d) (join x y) = 2*(dotProduct c x + dotProduct d y) := by
  simp only [join, sumElim_dotProduct_sumElim, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub]
  ring

theorem sign_sq {z : Int} : Iff (Sign z) (z*z = 1) := by
  constructor
  . rintro (rfl|rfl) <;> decide
  intro h
  have e : (z-1)*(z+1) = 0 := by nlinarith
  unfold Sign
  rcases mul_eq_zero.mp e with e|e <;> omega

theorem signs_dot {I : Type} [Fintype I] {w : I -> Int} (h : Signs w) :
    dotProduct w w = (Fintype.card I : Int) := by
  simp [dotProduct, fun i => sign_sq.mp (h i)]

theorem split_word {w : Word q} (h : Signs w) :
    Exists fun c => Exists fun d => w = join c d := by
  let c : Vec q := fun i => (w (.inl i) + w (.inr i)) / 2
  let d : Vec q := fun i => (w (.inl i) - w (.inr i)) / 2
  refine Exists.intro c (Exists.intro d ?_)
  funext k
  cases k with
  | inl i =>
    have h1 := h (.inl i)
    have h2 := h (.inr i)
    change _ = c i + d i
    unfold c d
    unfold Sign at h1 h2
    omega
  | inr i =>
    have h1 := h (.inl i)
    have h2 := h (.inr i)
    change _ = c i - d i
    unfold c d
    unfold Sign at h1 h2
    omega

theorem join_inj (h : join c d = join x y) : And (c = x) (d = y) := by
  have e (i : Idx q) : And (c i = x i) (d i = y i) := by
    have hp : c i + d i = x i + y i := congrFun h (.inl i)
    have hm : c i - d i = x i - y i := congrFun h (.inr i)
    omega
  exact And.intro (funext fun i => (e i).1) (funext fun i => (e i).2)

def Gram (M : Sq q) (k : Int) : Prop :=
  M * M.transpose = HSMul.hSMul k (1 : Sq q)

theorem gram_dot {M : Sq q} {k : Int} : Iff (Gram M k)
    (forall i j, dotProduct (M i) (M j) = if i=j then k else 0) := by
  have he (i j : Idx q) : (M * M.transpose) i j = dotProduct (M i) (M j) := rfl
  have e (i j : Idx q) : (HSMul.hSMul k (1 : Sq q)) i j = if i=j then k else 0 := by
    simp [Matrix.smul_apply, Matrix.one_apply]
  constructor
  . intro h i j
    rw [<- he, show M * M.transpose = _ from h, e]
  intro h
  exact Matrix.ext fun i j => (h i j).trans (e i j).symm

theorem Gram.dual {M : Sq q} {k : Int} (h : Gram M k) (hk : Ne k 0) :
    Gram M.transpose k := by
  have hdet : IsRegular (M.det * M.transpose.det) := by
    have e := congrArg Matrix.det h
    rw [det_mul, det_smul, det_one, mul_one] at e
    rw [e]
    exact (IsRegular.of_ne_zero hk).pow _
  have reg : IsLeftRegular M :=
    (isRegular_of_isLeftRegular_det hdet.of_mul_left.left).left
  unfold Gram
  rw [transpose_transpose]
  apply reg
  dsimp only
  rw [<- mul_assoc, show M * M.transpose = _ from h, Matrix.smul_mul,
    one_mul, Matrix.mul_smul, mul_one]

theorem Gram.dot {M : Sq q} {k : Int} (h : Gram M k) (hk : Ne k 0)
    (x y : Vec q) : dotProduct (M.mulVec x) (M.mulVec y) = k * dotProduct x y := by
  have e := h.dual hk
  unfold Gram at e
  rw [transpose_transpose] at e
  rw [<- dotProduct_transpose_mulVec, mulVec_mulVec, e, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm y x]

structure Pair (q : Nat) where
  order : 2 <= q
  U : Sq q
  V : Sq q
  signs : forall i, Signs (join (V i) (U i))
  low : Gram U (a q)
  high : Gram V (b q)

namespace Pair
variable (p : Pair q)

include p in
theorem apos : 0 < a q := by have := p.order; unfold a; omega
theorem bpos : 0 < b q := by unfold b; omega

def keep (i : Idx q) := join (p.V i) (p.U i)

theorem keep_dot (i j : Idx q) :
    dotProduct (p.keep i) (p.keep j) = if i=j then 4*(q:Int) else 0 := by
  rw [keep,keep,join_dot,gram_dot.mp p.high,gram_dot.mp p.low]
  unfold a b
  split <;> ring

def Rel (c d : Vec q) : Prop := p.V.mulVec c = -p.U.mulVec d

theorem cross : Iff (p.Rel c d) (forall i, dotProduct (p.keep i) (join c d) = 0) := by
  simp only [Rel, funext_iff, Pi.neg_apply, keep, join_dot, Matrix.mulVec]
  apply forall_congr'
  intro i
  change Iff (dotProduct (p.V i) c = -dotProduct (p.U i) d)
    (2*(dotProduct (p.V i) c + dotProduct (p.U i) d) = 0)
  constructor <;> intro h <;> omega

theorem balance (h : p.Rel c d) (g : p.Rel x y) :
    b q * dotProduct c x = a q * dotProduct d y := by
  rw [<- p.high.dot (by unfold b; omega) c x, <- p.low.dot (by have := p.order; unfold a; omega) d y,
    show p.V.mulVec c = _ from h, show p.V.mulVec x = _ from g, neg_dotProduct_neg]

theorem weights (h : p.Rel c d) (hs : Signs (join c d)) :
    And (dotProduct c c = a q) (dotProduct d d = b q) := by
  have e := signs_dot hs
  rw [join_dot, Fintype.card_sum, Fintype.card_fin] at e
  push_cast at e
  have u := p.balance h h
  have hq := p.order
  unfold a b at *
  have t : 2*(q:Int)*dotProduct c c = 2*(q:Int)*((q:Int)-1) := by
    have e2 : dotProduct c c + dotProduct d d = 2*(q:Int) := by omega
    linear_combination u + ((q:Int)-1) * e2
  have hh : dotProduct c c = (q:Int)-1 := by nlinarith [show (0:Int) < q by omega]
  omega

end Pair
end NearMiss.Levels.Completion
