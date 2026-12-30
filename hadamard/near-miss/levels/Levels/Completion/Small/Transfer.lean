module

public import Levels.Completion.Small.Signs
public import Levels.Completion.Small.Success
import Mathlib.Tactic

/-! Independent changes of row and column signs preserve the existence
of a completing transversal. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small
open Finset

variable {q : Nat} {X : Sq q} {r t c d : Vec q}

private theorem switched {x y : Vec q} (h : Signs (join x y)) (hc : Signs c) (hd : Signs d) :
    Signs (join (c*x) (d*y)) := by
  have both (i : Idx q) : And (Sign (c i * x i + d i * y i)) (Sign (c i * x i - d i * y i)) := by
    have h1 : Sign (x i + y i) := h (.inl i)
    have h2 : Sign (x i - y i) := h (.inr i)
    rcases hc i with a|a <;> rcases hd i with b|b <;>
      rw [a,b] <;> unfold Sign at * <;> omega
  rintro (i|i)
  . exact (both i).1
  exact (both i).2

private theorem switched_dot (hc : Signs c) (x y : Vec q) :
    dotProduct (c*x) (c*y) = dotProduct x y := by
  apply sum_congr rfl
  intro i _
  change c i * x i * (c i * y i) = _
  rw [mul_mul_mul_comm,sign_sq.mp (hc i),one_mul]

theorem gram_change {k : Int} (hg : Gram X k) (hr : Signs r) (hc : Signs c) :
    Gram (change r c X) k := by
  apply gram_dot.mpr
  intro i j
  have e (l) : change r c X l = HSMul.hSMul (r l) (c * X l) := rfl
  rw [e,e,smul_dotProduct,dotProduct_smul,switched_dot hc,gram_dot.mp hg]
  by_cases h : i = j
  . subst j
    simp only [ite_true,smul_eq_mul,<- mul_assoc,sign_sq.mp (hr i),one_mul]
  simp [h]

def changed (p : Pair q) (hr : Signs r) (ht : Signs t) (hc : Signs c) (hd : Signs d) :
    Pair q where
  U := change r c p.U
  V := change t d p.V
  signs := by
    intro i
    change Signs (join (fun j => t i * (d j * p.V i j)) (fun j => r i * (c j * p.U i j)))
    exact switched (p.signs i) (c := fun j => t i * d j) (d := fun j => r i * c j)
      (fun j => times (ht i) (hd j)) (fun j => times (hr i) (hc j)) |>
      fun h => by simpa [Pi.mul_def, mul_assoc] using h
  low := gram_change p.low hr hc
  high := gram_change p.high ht hd
  order := p.order

theorem transfer (p : Pair q) (hr : Signs r) (ht : Signs t) (hc : Signs c) (hd : Signs d)
    (s : Mask q) (hs : ((changed p hr ht hc hd).pick s).Complete) :
    (p.pick (fun i => if r i = t i then s i else !(s i))).Complete := by
  let m : Mask q := fun i => if r i = t i then s i else !(s i)
  let P := changed p hr ht hc hd
  have e (i) : (P.pick s).U i = HSMul.hSMul (t i) (c * (p.pick m).U i) := by
    funext j
    rcases hr i with a|a <;> rcases ht i with b|b <;> cases u : s i <;>
      simp [P,changed,Pair.pick,twist,change,m,u,a,b]
  have g (i) : (P.pick s).V i = HSMul.hSMul (t i) (d * (p.pick m).V i) := rfl
  cases hs with | intro f hf =>
  choose a b hab using fun i => split_word (q := q) (w := f i) (hf.1 i).1
  refine Exists.intro (fun i => join (d*a i) (c*b i)) (And.intro ?_ ?_)
  . intro i
    refine And.intro (switched (by rw [<- hab]; exact (hf.1 i).1) hd hc) ?_
    intro j
    have u : dotProduct (join ((P.pick s).V j) ((P.pick s).U j)) (f i) = 0 := (hf.1 i).2 j
    rw [hab,e,g,join_dot,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at u
    change dotProduct (join ((p.pick m).V j) ((p.pick m).U j)) (join (d*a i) (c*b i)) = 0
    rw [join_dot]
    have aux (z x y : Vec q) : dotProduct (z*x) y = dotProduct x (z*y) := by
      apply sum_congr rfl
      intro k _
      simp only [Pi.mul_apply]
      ring
    rw [aux,aux] at u
    rcases ht j with h|h <;> rw [h] at u <;> omega
  intro i j hij
  have u := hf.2 i j hij
  rw [hab,hab,join_dot] at u
  rw [join_dot,switched_dot hd,switched_dot hc]
  exact u

theorem supported_success (p : Pair 6) {s : Support} (h : Listed s)
    (hu : Supported s p.U) (hv : Supported (other 6 s) p.V) : p.Admits := by
  cases normalize_signs hu with | intro r hr =>
  cases hr with | intro c a =>
  cases normalize_signs hv with | intro t ht =>
  cases ht with | intro d b =>
  cases normalized_success (changed p a.1 b.1 a.2.1 b.2.1) h a.2.2 b.2.2 with
  | intro m hm => exact Exists.intro _ (transfer p a.1 b.1 a.2.1 b.2.1 m hm)

theorem all_eight (p : Pair 2) (s : Mask 2) : (p.pick s).Complete := by
  apply ((p.pick s).basis_iff (by decide)).mpr
  refine Exists.intro 1 (And.intro ?_ ?_)
  . simp [Gram,a]
  intro i j
  simp [a]

end NearMiss.Levels.Completion.Small
