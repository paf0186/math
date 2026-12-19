module

public import TwoPair.Cycles
public import Mathlib.FieldTheory.Finite.Basic

/-!
# One field component per cycle

For any injective evaluation of a binary space with the squaring law
on a permutation, the fixed fields of the cycle powers have the full
predicted sizes. Injectivity and a polynomial bound imply surjectivity.
-/

@[expose] public section

noncomputable section
namespace TwoPair.Bin.Cycles

open Finset Polynomial
open scoped Classical

variable {X T : Type} [Fintype X] [Fintype T]
  {F : Type} [Field F] [CharP F 2] (p : Equiv.Perm X)

def component (F : Type) [Field F] [CharP F 2] (i : Idx p) : Subfield F :=
  (iterateFrobenius F 2 (degree p i)).eqLocusField (RingHom.id F)

theorem component_iff {i : Idx p} {x : F} :
    x ∈ component p F i ↔ x ^ (2 ^ degree p i) = x := by
  rw [component,RingHom.mem_eqLocusField,iterateFrobenius_def,RingHom.id_apply]

def roots (F : Type) [Field F] (i : Idx p) : Finset F :=
  (Polynomial.X^(2^degree p i : ℕ) - Polynomial.X : Polynomial F).roots.toFinset

theorem mem_roots_aux (i : Idx p) (x : component p F i) : x.val ∈ roots p F i := by
  have hn := Nat.one_lt_two_pow (deg_pos p i).ne'
  rw [roots,Multiset.mem_toFinset,mem_roots',IsRoot,eval_sub,eval_pow,eval_X,sub_eq_zero]
  refine ⟨fun h => ?_,(component_iff p).mp x.property⟩
  have e := congrArg (fun g : Polynomial F => g.coeff 1) h
  simp [coeff_X_pow,hn.ne] at e

def includeRoot (i : Idx p) (x : component p F i) : ↥(roots p F i) :=
  ⟨x.val,mem_roots_aux p i x⟩

theorem root_injective (i : Idx p) :
    Function.Injective (includeRoot (F:=F) p i) :=
  fun _ _ he => Subtype.ext (congrArg (fun y : ↥(roots p F i) => y.val) he)

instance componentFinite (i : Idx p) : Fintype (component p F i) :=
  Fintype.ofInjective _ (root_injective p i)

theorem size_le (i : Idx p) : Fintype.card (component p F i) ≤ 2 ^ degree p i := by
  refine (Fintype.card_le_of_injective _ (root_injective p i)).trans ?_
  rw [Fintype.card_coe,roots]
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  refine (natDegree_sub_le ..).trans ?_
  simp [Nat.one_le_pow _ _ (by decide : 0 < 2)]

structure Chart where
  eval : T → X → F
  inj : Function.Injective eval
  step (a x) : eval a (p x) = (eval a x)^2
  size : Fintype.card T = 2 ^ Fintype.card X

variable {p}
namespace Chart

variable (h : Chart (T:=T) (F:=F) p)

omit [CharP F 2] in
theorem iterate (a : T) (x : X) (n : ℕ) : h.eval a ((p^n) x) = (h.eval a x)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' p,Equiv.Perm.mul_apply,h.step,ih,← pow_mul,pow_succ]

def pack (a : T) (i : Idx p) : component p F i :=
  ⟨h.eval a (rep p i), (component_iff p).mpr (by rw [← h.iterate,period])⟩

theorem pack_injective : Function.Injective h.pack := by
  intro a b he
  apply h.inj
  funext x
  have e : h.eval a (rep p (idx p x)) = h.eval b (rep p (idx p x)) :=
    congrArg Subtype.val (congrFun he (idx p x))
  obtain ⟨n,hn⟩ := reach p x
  calc
    _ = h.eval a ((p^n) (rep p (idx p x))) := by rw [hn]
    _ = h.eval b ((p^n) (rep p (idx p x))) := by rw [h.iterate,h.iterate,e]
    _ = _ := by rw [hn]

include h in
theorem prod_size : (∏ i, Fintype.card (component p F i)) = ∏ i, 2 ^ degree p i := by
  refine le_antisymm (prod_le_prod fun _ _ => size_le _ _) ?_
  have e := Fintype.card_le_of_injective _ h.pack_injective
  rw [Fintype.card_pi,h.size] at e
  rw [prod_pow_eq_pow_sum,partition]
  exact e

include h in
theorem size_component (i : Idx p) : Fintype.card (component p F i) = 2 ^ degree p i := by
  have e := h.prod_size
  have le : ∏ j ∈ univ.erase i, Fintype.card (component p F j) ≤
      ∏ j ∈ univ.erase i, 2 ^ degree p j :=
    prod_le_prod fun _ _ => size_le _ _
  have hp : 0 < ∏ j ∈ univ.erase i, Fintype.card (component p F j) :=
    prod_pos fun _ _ => Fintype.card_pos
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ (fun j => 2 ^ degree p j)
    (mem_univ i)] at e
  refine le_antisymm (size_le p i) (le_of_not_gt fun hlt => ?_)
  exact ne_of_lt ((Nat.mul_lt_mul_of_pos_left hlt hp).trans_le (Nat.mul_le_mul_right _ le)) e

theorem bijective : Function.Bijective h.pack := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨h.pack_injective,?_⟩
  rw [Fintype.card_pi,h.prod_size,prod_pow_eq_pow_sum,partition,h.size]

def equiv : T ≃ ((i : Idx p) → component p F i) := Equiv.ofBijective h.pack h.bijective

end Chart
end TwoPair.Bin.Cycles
