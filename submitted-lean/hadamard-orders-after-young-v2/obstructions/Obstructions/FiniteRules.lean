import Obstructions.Center
import Obstructions.Counting
import Obstructions.Products
import Obstructions.Reduction

/-! Farrell, 2612.09452v1, Theorem 7.2. -/

namespace Obstructions
open scoped Classical

variable {S : Type} (G : System S)

/-- Count each reachable natural length once, including zero if reachable. -/
noncomputable def System.count (X : Real) : Nat :=
  ((Finset.range (Nat.floor X + 1)).filter
    (fun n : Nat => Membership.mem G.lengths (n : Real))).card

private theorem count_bound (hs : Sparse G.lengths) (e : Real) (he : 0 < e) :
    exists C : Real, 1 <= C /\ forall X : Real, 1 <= X ->
      (G.count X : Real) <= C * X ^ e := by
  refine Exists.elim (hs e he) ?_
  intro C hC
  refine Exists.intro C (And.intro hC.1 ?_)
  intro X hX
  refine Exists.elim (hC.2 X hX) ?_
  intro F hF
  apply le_trans _ hF.1
  apply Nat.cast_le.mpr
  unfold System.count
  apply Finset.card_le_card_of_injOn (fun n : Nat => (n : Real)) _
    (Nat.cast_injective.injOn)
  intro n hn
  have h := Finset.mem_filter.mp hn
  refine hF.2 _ h.2 ?_
  exact (Nat.le_floor_iff (zero_le_one.trans hX)).mp
    (Nat.le_of_lt_succ (Finset.mem_range.mp h.1))

/-- Count distinct reachable lengths and give arbitrarily large missing
sums, even allowing any number of summands up to the proposed order. -/
theorem finite_rules [Fintype S] (hG : G.Valid) :
    (forall e : Real, 0 < e -> exists C : Real, 1 <= C /\
      forall X : Real, 1 <= X -> (G.count X : Real) <= C * X ^ e) /\
    forall k M : Nat, exists n : Nat, M <= n /\
      forall j : Nat, j <= k -> forall v : Fin j -> Real,
        (forall i, Membership.mem G.lengths (v i)) -> Ne (Finset.univ.sum v) (n : Real) := by
  have hs := System.sparse_of_inputs count_lemmas common_center sparse_products hG
  refine And.intro (count_bound G hs) (count_lemmas.no_basis G.lengths hs ?_)
  intro x hx
  exact Exists.elim hx (fun _ hn => System.val_nonneg hG hn)

end Obstructions
