module
public import OddPart.Assembly

/-! Keep the index sets and their norms in the concatenation of
Verma arXiv:2612.27940, Section 3.4 (anc/lean/OddPart/Cover.lean). -/
@[expose] public section
namespace OddPart
open Matrix

def Inside {n : Nat} (d m : Nat) (t : Fin n) : Prop := d <= t.val /\ t.val < d+m

structure Block (n d m : Nat) [NeZero n] (I : Type) [Fintype I] where
  b : I -> Sq (Fin n)
  circ : forall i, Cyclic (b i)
  norm : Finset.univ.sum (fun i => b i * (b i)^T) = (m:Int) .* (1 : Sq (Fin n))
  onBlock : forall x y, Inside d m (y-x) -> Active (fun i => b i x y)
  offBlock : forall x y, Not (Inside d m (y-x)) -> Blank (fun i => b i x y)

variable {n d m l a r x y : Nat} [NeZero n] {I D : Type} [Fintype I] [Fintype D]

def Block.join (X : Block n d m I) (Y : Block n (d+m) l D) :
    Block n d (m+l) (Sum I D) where
  b := Sum.elim X.b Y.b
  circ := by
    intro i
    cases i with
    | inl i => exact X.circ i
    | inr i => exact Y.circ i
  norm := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, X.norm, Y.norm, Nat.cast_add, add_smul]
  onBlock := by
    intro u v h
    unfold Inside at h
    by_cases left : (v-u).val < d+m
    . cases X.onBlock u v (by unfold Inside; omega) with | intro i hi =>
      refine Exists.intro (.inl i) (And.intro hi.1 ?_)
      intro j ne
      cases j with
      | inl j => exact hi.2 j (by intro e; subst j; exact ne rfl)
      | inr j => exact Y.offBlock u v (by unfold Inside; omega) j
    . cases Y.onBlock u v (by unfold Inside; omega) with | intro i hi =>
      refine Exists.intro (.inr i) (And.intro hi.1 ?_)
      intro j ne
      cases j with
      | inl j => exact X.offBlock u v (by unfold Inside; omega) j
      | inr j => exact hi.2 j (by intro e; subst j; exact ne rfl)
  offBlock := by
    intro u v h i
    unfold Inside at h
    cases i with
    | inl j => exact X.offBlock u v (by unfold Inside; omega) j
    | inr j => exact Y.offBlock u v (by unfold Inside; omega) j

def Block.relabel (b : Block n d m I) (e : Equiv I D) : Block n d m D where
  b := fun i => b.b (e.symm i)
  circ := fun i => b.circ _
  norm := (e.symm.sum_comp (fun i => b.b i * (b.b i)^T)).trans b.norm
  onBlock := by
    intro u v h
    cases b.onBlock u v h with | intro i hi =>
    refine Exists.intro (e i) (And.intro ?_ ?_)
    . simpa only [Equiv.symm_apply_apply] using hi.1
    . intro j ne
      exact hi.2 _ (fun eq => ne (e.symm_apply_eq.mp eq))
  offBlock := fun u v h i => b.offBlock u v h _

def Block.masks (b : Block (2*a+1) 1 a (Fin r)) : Masks a r where
  b := b.b
  circ := b.circ
  norm := b.norm
  hole := fun u => b.offBlock u u (by simp [Inside])
  partition := by
    intro u v ne
    have nz := sub_ne_zero.mpr ne.symm
    have ht : (v-u).val <> 0 := fun h => nz (Fin.ext h)
    have hn : (u-v).val = 2*a+1 - (v-u).val := by
      rw [<- neg_sub v u, Fin.val_neg, ite_eq_right nz]
    by_cases h : (v-u).val <= a
    . exact Or.inl (And.intro (b.onBlock u v (by unfold Inside; omega))
        (b.offBlock v u (by unfold Inside; omega)))
    . exact Or.inr (And.intro (b.offBlock u v (by unfold Inside; omega))
        (b.onBlock v u (by unfold Inside; omega)))

def Cover (n m : Nat) [NeZero n] (I : Type) [Fintype I] : Prop :=
  forall d, d+m <= n -> Nonempty (Block n d m I)

theorem split_of_covers (hr : Fintype.card I + (Fintype.card I + Fintype.card I) = r)
    (cover : forall m, m <= a -> Cover (2*a+1) m I) (bound : x+y <= a) :
    Nonempty (Split a r x y) := by
  classical
  let z := a - (x+y)
  cases cover x (by omega) 1 (by omega) with | intro X =>
  cases cover y (by omega) (1+x) (by omega) with | intro Y =>
  cases cover z (by unfold z; omega) (1+x+y) (by unfold z; omega) with | intro Z =>
  let e : Equiv (Sum I (Sum I I)) (Fin r) :=
    Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sum] using hr)
  let L : Function.Embedding I (Fin r) :=
    Function.Embedding.mk (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h))
  let R : Function.Embedding I (Fin r) :=
    Function.Embedding.mk (fun i => e (.inr (.inl i)))
      (fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h)))
  have dis : Disjoint (Finset.univ.map L) (Finset.univ.map R) := by
    apply Finset.disjoint_left.mpr
    intro k h1 h2
    cases Finset.mem_map.mp h1 with | intro i hi =>
    cases Finset.mem_map.mp h2 with | intro j hj =>
    have bad : (Sum.inl i : Sum I (Sum I I)) = .inr (.inl j) :=
      e.injective (hi.2.trans hj.2.symm)
    contradiction
  let joined := (X.join (Y.join Z)).relabel e
  have bx (i : I) : joined.b (L i) = X.b i := by
    change joined.b (e (.inl i)) = _
    simp [joined, Block.join, Block.relabel]
  have by' (i : I) : joined.b (R i) = Y.b i := by
    change joined.b (e (.inr (.inl i))) = _
    simp [joined, Block.join, Block.relabel]
  have pack (b : Block (2*a+1) 1 a (Fin r)) (h1 : forall i, b.b (L i) = X.b i)
      (h2 : forall i, b.b (R i) = Y.b i) : Nonempty (Split a r x y) := by
    refine Nonempty.intro (Split.mk b.masks _ _ dis ?_ ?_)
    . simp only [Block.masks, Finset.sum_map, h1, X.norm]
    . simp only [Block.masks, Finset.sum_map, h2, Y.norm]
  have eq : x+(y+z) = a := by unfold z; omega
  clear_value joined
  generalize x+(y+z) = j at joined bx by' eq
  subst j
  exact pack joined bx by'

end OddPart
