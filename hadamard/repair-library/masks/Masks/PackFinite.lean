import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

namespace Masks

open Finset Function
open scoped BigOperators

noncomputable section

variable {Row Col : Type*} [DecidableEq Row] [DecidableEq Col]

/-- The edges incident with one row. -/
def rowEdges (E : Finset (Prod Row Col)) (i : Row) : Finset (Prod Row Col) :=
  E.filter fun p => p.1 = i

/-- The edges incident with one column. -/
def colEdges (E : Finset (Prod Row Col)) (j : Col) : Finset (Prod Row Col) :=
  E.filter fun p => p.2 = j

/-- The rows incident with every column in an ordered list of distinct columns. -/
def commonRows (E : Finset (Prod Row Col)) (S : Finset Row) {T : Finset Col} {b : Nat}
    (g : Embedding (Fin b) T) : Finset Row :=
  S.filter fun i => forall y, Membership.mem E (i, (g y).val)

private theorem rowNeighbors_card (E : Finset (Prod Row Col)) (T : Finset Col)
    (hT : forall p, Membership.mem E p -> Membership.mem T p.2) (i : Row) :
    (T.bipartiteAbove (fun i j => Membership.mem E (i, j)) i).card = (rowEdges E i).card := by
  refine card_bij (fun j _ => (i, j)) ?_ ?_ ?_
  . simp [rowEdges]
  . intro j _ k _ h
    exact congrArg Prod.snd h
  . intro p hp
    simp only [rowEdges, mem_filter] at hp
    refine Exists.intro p.2 (Exists.intro (mem_filter.mpr (And.intro (hT _ hp.1) ?_)) ?_)
    . rw [<- hp.2]; exact hp.1
    . exact Prod.ext hp.2.symm rfl

omit [DecidableEq Col] in
theorem sum_rowEdges (E : Finset (Prod Row Col)) (S : Finset Row)
    (hS : forall p, Membership.mem E p -> Membership.mem S p.1) :
    S.sum (fun i => (rowEdges E i).card) = E.card :=
  (card_eq_sum_card_fiberwise hS).symm

private theorem sub_pow_le_descFactorial (d b : Nat) :
    (d - b) ^ b <= d.descFactorial b := by
  calc
    (d - b) ^ b = (range b).prod (fun _ => d - b) := by simp
    _ <= (range b).prod (fun k => d - k) :=
      prod_le_prod fun k hk => Nat.sub_le_sub_left (Nat.le_of_lt (mem_range.mp hk)) d
    _ = _ := (Nat.descFactorial_eq_prod_range d b).symm

private theorem adjacentEmbeddings_card (E : Finset (Prod Row Col)) (T : Finset Col)
    (b : Nat) (i : Row) :
    ((univ : Finset (Embedding (Fin b) T)).bipartiteAbove
      (fun i g => forall y, Membership.mem E (i, (g y).val)) i).card =
      ((T.bipartiteAbove (fun i j => Membership.mem E (i, j)) i).card).descFactorial b := by
  let U := T.bipartiteAbove (fun i j => Membership.mem E (i, j)) i
  let A := (univ : Finset (Embedding (Fin b) T)).bipartiteAbove
    (fun i g => forall y, Membership.mem E (i, (g y).val)) i
  have he : Equiv A (Embedding (Fin b) U) := {
    toFun := fun g => Embedding.mk
      (fun y => Subtype.mk (g.val y).val (mem_filter.mpr
        (And.intro (g.val y).property ((mem_filter.mp g.property).2 y))))
      (fun _ _ h => g.val.injective (Subtype.ext (congrArg (fun v : U => (v : Col)) h)))
    invFun := fun g => Subtype.mk
      (Embedding.mk
        (fun y => Subtype.mk (g y).val (mem_filter.mp (g y).property).1)
        (fun _ _ h => g.injective (Subtype.ext (congrArg (fun v : T => (v : Col)) h))))
      (mem_filter.mpr (And.intro (mem_univ _) (fun y => (mem_filter.mp (g y).property).2)))
    left_inv := by intro g; apply Subtype.ext; ext y; rfl
    right_inv := by intro g; ext y; rfl
  }
  calc
    A.card = Fintype.card A := (Fintype.card_coe A).symm
    _ = Fintype.card (Embedding (Fin b) U) := Fintype.card_congr he
    _ = _ := by simp [U]

/-- Averaging over ordered choices of distinct columns. The sides may have fewer than
`R` vertices. Here `q` is a lower bound on the density after padding to an `R` by `R`
square. -/
theorem exists_commonRows (E : Finset (Prod Row Col)) (S : Finset Row) (T : Finset Col)
    {R b : Nat} {q : Real} (hE : E <= S.product T) (hS : S.card <= R) (hT : T.card <= R)
    (hR : 0 < R) (hb : 0 < b) (hq : 0 < q) (hdense : q * (R : Real) ^ 2 <= E.card)
    (hroom : (b : Real) <= q * R / 2) :
    exists g : Embedding (Fin b) T, (R : Real) * (q / 2) ^ b <= (commonRows E S g).card := by
  classical
  let d (i : Row) := (T.bipartiteAbove (fun i j => Membership.mem E (i, j)) i).card
  let z (i : Row) := ((d i - b : Nat) : Real)
  let r : Real := S.card
  let v : Real := q * R / 2
  let u : Real := (S.sum z) / r
  have hd : S.sum d = E.card := by
    simpa only [d, rowNeighbors_card E T (fun p hp => (mem_product.mp (hE hp)).2)]
      using sum_rowEdges E S (fun p hp => (mem_product.mp (hE hp)).1)
  have hnonempty : S.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hd
    have hpos : 0 < q * (R : Real) ^ 2 := by positivity
    rw [<- hd, Nat.cast_zero] at hdense
    linarith
  have hr : 0 < r := by change 0 < (S.card : Real); exact_mod_cast hnonempty.card_pos
  have hrR : r <= (R : Real) := by change (S.card : Real) <= R; exact_mod_cast hS
  have hv : 0 <= v := by dsimp [v]; positivity
  have hz : forall i, 0 <= z i := fun i => Nat.cast_nonneg _
  have hsum : (E.card : Real) <= (S.sum z) + r * b := by
    calc
      (E.card : Real) = S.sum (fun i => (d i : Real)) := by exact_mod_cast hd.symm
      _ <= S.sum (fun i => z i + b) := by
        refine sum_le_sum fun i _ => ?_
        dsimp [z]
        exact_mod_cast (show d i <= d i - b + b by omega)
      _ = _ := by simp [r, sum_add_distrib]
  have hRv : (R : Real) * v <= S.sum z := by
    have hx := mul_le_mul_of_nonneg_left hroom hr.le
    have hy := mul_le_mul_of_nonneg_right hrR hv
    change r * b <= r * v at hx
    dsimp only [v] at hx hy
    change (R : Real) * (q * R / 2) <= S.sum z
    nlinarith only [hx, hy, hsum, hdense]
  have heu : r * u = S.sum z := by
    dsimp [u]; field_simp [hr.ne']
  have huv : v <= u := by
    unfold u
    field_simp [hr]
    refine le_trans ?_ hRv
    rw [mul_comm v]
    exact mul_le_mul_of_nonneg_right hrR hv
  have hmean : r * u ^ b <= S.sum (fun i => z i ^ b) := by
    have hJ := Real.pow_arith_mean_le_arith_mean_pow S (fun _ => 1 / r) z
      (fun _ _ => one_div_nonneg.mpr hr.le)
      (by simp only [sum_const, nsmul_eq_mul]; change r * (1 / r) = 1; field_simp [hr.ne'])
      (fun i _ => hz i) b
    rw [<- mul_sum, <- mul_sum, one_div_mul_eq_div, one_div_mul_eq_div] at hJ
    change u ^ b <= _ at hJ
    field_simp [hr] at hJ
    simpa only [mul_comm] using hJ
  have hlower : (R : Real) * v ^ b <= S.sum (fun i => ((d i).descFactorial b : Real)) := by
    cases b with
    | zero => omega
    | succ k =>
      calc
        (R : Real) * v ^ (k + 1) = (R * v) * v ^ k := by rw [pow_succ']; ring
        _ <= (r * u) * u ^ k := by
          rw [heu]
          exact mul_le_mul hRv (by gcongr) (pow_nonneg hv _) (by positivity)
        _ = r * u ^ (k + 1) := by rw [pow_succ']; ring
        _ <= S.sum (fun i => z i ^ (k + 1)) := hmean
        _ <= _ := sum_le_sum fun i _ => by
          dsimp [z]
          exact_mod_cast sub_pow_le_descFactorial (d i) (k + 1)
  have hcount : S.sum (fun i => (d i).descFactorial b) =
      univ.sum (fun g : Embedding (Fin b) T => (commonRows E S g).card) := by
    simpa only [adjacentEmbeddings_card E T b, commonRows, bipartiteBelow, d] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := S) (t := univ) (fun (i : Row) (g : Embedding (Fin b) T) => forall y, Membership.mem E (i, (g y).val)))
  have htotal : (R : Real) * v ^ b <= univ.sum (fun g : Embedding (Fin b) T => ((commonRows E S g).card : Real)) := by
    rw [<- Nat.cast_sum, <- hcount, Nat.cast_sum]
    exact hlower
  by_contra! h
  let w : Real := R * (q / 2) ^ b
  have hpos : 0 < (R : Real) * v ^ b := by dsimp [v]; positivity
  have hg : (univ : Finset (Embedding (Fin b) T)).Nonempty := by
    by_contra! hempty
    rw [hempty, sum_empty] at htotal
    linarith
  have hcols : (Fintype.card (Embedding (Fin b) T) : Real) <= (R : Real) ^ b := by
    exact_mod_cast (calc
      Fintype.card (Embedding (Fin b) T) = T.card.descFactorial b := by simp
      _ <= T.card ^ b := Nat.descFactorial_le_pow _ _
      _ <= R ^ b := Nat.pow_le_pow_left hT _)
  have hlt : (univ.sum (fun g : Embedding (Fin b) T => ((commonRows E S g).card : Real))) <
      (Fintype.card (Embedding (Fin b) T) : Real) * w := by
    simpa using sum_lt_sum_of_nonempty hg (fun g _ => h g)
  have hle : (Fintype.card (Embedding (Fin b) T) : Real) * w <= (R : Real) * v ^ b := by
    calc
      _ <= (R : Real) ^ b * w := mul_le_mul_of_nonneg_right hcols (by dsimp [w]; positivity)
      _ = _ := by dsimp [w, v]; rw [show q * (R : Real) / 2 = R * (q / 2) by ring, mul_pow]; ring
  exact (not_lt_of_ge (hle.trans htotal)) hlt

/-- Edges left after deleting all edges incident with the specified rows or columns. -/
def deleteLines (E : Finset (Prod Row Col)) (I : Finset Row) (J : Finset Col) :
    Finset (Prod Row Col) :=
  E.filter fun c => Not (Membership.mem I c.1) /\ Not (Membership.mem J c.2)

theorem card_le_deleteLines_add (E : Finset (Prod Row Col)) (I : Finset Row) (J : Finset Col)
    (dr dc : Nat) (hr : forall i, Membership.mem I i -> (rowEdges E i).card <= dr)
    (hc : forall j, Membership.mem J j -> (colEdges E j).card <= dc) :
    E.card <= (deleteLines E I J).card + (I.card * dr + J.card * dc) := by
  let U := I.biUnion (rowEdges E)
  let V := J.biUnion (colEdges E)
  have hcover : E <= max (deleteLines E I J) (max U V) := by
    intro p hp
    by_cases hi : Membership.mem I p.1
    . exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
        (Exists.intro p.1 (And.intro hi (mem_filter.mpr (And.intro hp rfl))))))
    by_cases hj : Membership.mem J p.2
    . exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
        (Exists.intro p.2 (And.intro hj (mem_filter.mpr (And.intro hp rfl))))))
    exact mem_union_left _ (mem_filter.mpr (And.intro hp (And.intro hi hj)))
  have hU : U.card <= I.card * dr :=
    card_biUnion_le.trans (by simpa using sum_le_sum (fun i hi => hr i hi))
  have hV : V.card <= J.card * dc :=
    card_biUnion_le.trans (by simpa using sum_le_sum (fun j hj => hc j hj))
  exact (card_le_card hcover).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add hU hV)) _

private def prependBlock {a l : Nat} (f : Embedding (Fin a) Row) (g : Embedding (Prod (Fin l) (Fin a)) Row)
    (h : forall x y, Ne (f x) (g y)) : Embedding (Prod (Fin (l + 1)) (Fin a)) Row where
  toFun p := Fin.cases (f p.2) (fun i => g (i, p.2)) p.1
  inj' := by
    intro p q
    cases p
    rename_i i x
    cases q
    rename_i j y
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    . intro he
      have hxy := f.injective (by simpa using he)
      subst y
      rfl
    . intro he
      exact (h x (j, y) (by simpa using he)).elim
    . intro he
      exact (h y (i, x) (by simpa using he.symm)).elim
    . intro he
      have hh : (i, x) = (j, y) := g.injective (by simpa using he)
      exact congrArg (fun p : Prod (Fin l) (Fin a) => (p.1.succ, p.2)) hh

/-- Greedy packing with a reserve for the cost of deleting each chosen block.
The embeddings guarantee disjoint rows and disjoint columns across all blocks. -/
theorem pack_blocks_of_density (E : Finset (Prod Row Col)) (S : Finset Row) (T : Finset Col)
    {R l a b dr dc : Nat} {q : Real} (hE : E <= S.product T)
    (hS : S.card <= R) (hT : T.card <= R) (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hroom : (b : Real) <= q * R / 2)
    (hsize : (a : Real) <= R * (q / 2) ^ b)
    (hr : forall i, (rowEdges E i).card <= dr) (hc : forall j, (colEdges E j).card <= dc)
    (hbudget : q * (R : Real) ^ 2 + (l * (a * dr + b * dc) : Nat) <= E.card) :
    exists (f : Embedding (Prod (Fin l) (Fin a)) Row) (g : Embedding (Prod (Fin l) (Fin b)) Col),
      forall i x y, Membership.mem E (f (i, x), g (i, y)) := by
  classical
  induction l generalizing E with
  | zero => exact Exists.intro Embedding.ofIsEmpty (Exists.intro Embedding.ofIsEmpty (fun i => i.elim0))
  | succ l ih =>
    have hden : q * (R : Real) ^ 2 <= E.card :=
      le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hbudget
    have hcRows := exists_commonRows E S T hE hS hT hR hb hq hden hroom
    let gs := hcRows.choose
    have hgs := hcRows.choose_spec
    have hfcard : a <= (commonRows E S gs).card := by exact_mod_cast hsize.trans hgs
    let f : Embedding (Fin a) Row := (Fin.castLEEmb hfcard).trans
      ((commonRows E S gs).equivFinOfCardEq rfl).symm.toEmbedding |>.trans
      (Embedding.subtype _)
    let g : Embedding (Fin b) Col := gs.trans (Embedding.subtype _)
    have hf_mem (x : Fin a) : Membership.mem (commonRows E S gs) (f x) :=
      (((commonRows E S gs).equivFinOfCardEq rfl).symm (Fin.castLEEmb hfcard x)).property
    have hblock (x : Fin a) (y : Fin b) : Membership.mem E (f x, g y) :=
      (mem_filter.mp (hf_mem x)).2 y
    let I := univ.map f
    let J := univ.map g
    let E' := deleteLines E I J
    have hE' : E' <= E := filter_subset _ _
    have hI : I.card = a := by simp [I]
    have hJ : J.card = b := by simp [J]
    have hcost := card_le_deleteLines_add E I J dr dc (fun i _ => hr i) (fun j _ => hc j)
    rw [hI, hJ] at hcost
    have hcost' :
        (E.card : Real) <= E'.card + ((a * dr + b * dc : Nat) : Real) := by
      exact_mod_cast hcost
    have hbudget' : q * (R : Real) ^ 2 + (l * (a * dr + b * dc) : Nat) <= E'.card := by
      rw [Nat.succ_mul, Nat.cast_add] at hbudget
      linarith only [hbudget, hcost']
    have hr' (i : Row) : (rowEdges E' i).card <= dr :=
      (card_le_card (filter_subset_filter _ hE')).trans (hr i)
    have hc' (j : Col) : (colEdges E' j).card <= dc :=
      (card_le_card (filter_subset_filter _ hE')).trans (hc j)
    have hpack := ih E' (hE'.trans hE) hr' hc' hbudget'
    let f' := hpack.choose
    let g' := hpack.choose_spec.choose
    have hblocks := hpack.choose_spec.choose_spec
    have hf_sep (x : Fin a) (p : Prod (Fin l) (Fin a)) : Ne (f x) (f' p) := by
      have hp := (mem_filter.mp (hblocks p.1 p.2 (Fin.mk 0 hb))).2.1
      intro he
      apply hp
      rw [<- he]
      exact mem_map.mpr (Exists.intro x (And.intro (mem_univ _) rfl))
    have hg_sep (y : Fin b) (p : Prod (Fin l) (Fin b)) : Ne (g y) (g' p) := by
      have hp := (mem_filter.mp (hblocks p.1 (Fin.mk 0 ha) p.2)).2.2
      intro he
      apply hp
      rw [<- he]
      exact mem_map.mpr (Exists.intro y (And.intro (mem_univ _) rfl))
    refine Exists.intro (prependBlock f f' hf_sep) (Exists.intro (prependBlock g g' hg_sep) (fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    . intro x y
      change Membership.mem E (f x, g y)
      exact hblock x y
    . intro x y
      change Membership.mem E (f' (i, x), g' (i, y))
      exact hE' (hblocks i x y)

end
end Masks
