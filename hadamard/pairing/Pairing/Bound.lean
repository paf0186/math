import Pairing.Signs

open Matrix
namespace Young.Witness

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {N b : Nat} {S : J -> Finset L} (w : Witness N S)

include w in
theorem pattern_card (i : J) : (S i).card = N := by
  have total : Finset.univ.sum (fun j => (w.W i j)^2) = (N : Real) := by
    simpa [Matrix.mul_apply, pow_two] using
      congrArg (fun M : Matrix J J Real => M i i) w.gram
  have h := Finset.sum_congr (show (Finset.univ : Finset L) = Finset.univ from rfl)
    (fun l _ => w.inc i l)
  rw [Finset.sum_comm] at h
  have member (l : L) : @ite Real (Membership.mem (S i) l) (Classical.propDecidable _) 1 0 =
      if Membership.mem (S i) l then 1 else 0 := by split <;> simp_all
  simp_rw [member] at h
  have key : (N : Real) = (S i).card := by simpa [total, Finset.sum_boole] using h
  exact_mod_cast key.symm

def mask (i : J) : Finset J := Finset.univ.filter (fun j => Membership.mem (S i) (w.lab j))

theorem mask_card (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    (h : BalancedCounts S) (i : J) : (w.mask i).card = N * b := by
  have mem (j : J) (hj : Membership.mem (w.mask i) j) : Membership.mem (S i) (w.lab j) :=
    (Finset.mem_filter.mp hj).2
  rw [Finset.card_eq_sum_card_fiberwise (f := w.lab) (s := w.mask i) (t := S i) mem]
  have same (l : L) (hl : Membership.mem (S i) l) :
      (w.mask i).filter (fun j => w.lab j = l) = Finset.univ.filter (fun j => w.lab j = l) := by
    ext j
    by_cases he : w.lab j = l <;> simp [mask, he, hl]
  calc
    _ = (S i).sum (fun _ => b) := by
      refine Finset.sum_congr rfl (fun l hl => ?_)
      rw [same l hl, <- Fintype.card_subtype]
      exact w.width pos rows h l
    _ = _ := by simp [w.pattern_card i]

variable {w} {U V : Matrix J J Real} {p : Matching S} (u : Matching.Orientation p)

/-- Distinct components are orthogonal even on just the labels seen by i. -/
theorem cross_sum (a : w.Blocks U) (d : w.Blocks V) (i j : J)
    (diff : Not (Quot.mk (w.link p U V) i = Quot.mk (w.link p U V) j)) :
    (w.mask i).sum (fun k => w.fill u U V i k * w.fill u U V j k) = 0 := by
  have ne : Not (i = j) := fun e => diff (congrArg _ e)
  have free : And (w.edge p U V i j 1) (w.edge p U V i j (-1)) := by
    by_contra bad
    exact diff (Quot.sound (Or.inr bad))
  let X := w.W * U
  let Y := w.W * V
  have sums : And ((X * X.transpose) i j = 0) ((X * Y.transpose) i (p.val j) = 0) := by
    simp only [edge, ite_eq_right ne, one_mul, neg_mul] at free
    unfold X Y
    constructor <;> linarith [free.1.1, free.2.1, free.1.2, free.2.2]
  calc
    _ = Finset.univ.sum (fun k => X i k * w.fill u U V j k) := by
      rw [mask, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split
      case isTrue h =>
        have hn : Not (Membership.mem (S (p.val i)) (w.lab k)) := by
          rw [p.property.2, Finset.mem_compl, not_not]
          exact h
        rw [fill, Matrix.add_apply, Matrix.mul_assoc, Matching.act,
          block_miss d hn, mul_zero, add_zero]
      case isFalse h => rw [show X i k = 0 from block_miss a h, zero_mul]
    _ = (X * X.transpose) i j + Matching.sign u j * (X * Y.transpose) i (p.val j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
        <- Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [fill, Matrix.add_apply, Matrix.mul_assoc, Matching.act, transpose_apply, transpose_apply]
      unfold X Y
      ring
    _ = 0 := by rw [sums.1, sums.2, mul_zero, add_zero]

omit [Fintype L] in
private theorem group_product (w : Witness N S) (i : J) (f : J -> Real) :
    (S i).prod (fun l => (Finset.univ.filter (fun k => w.lab k = l)).prod f) =
      (w.mask i).prod f := by
  have mem (j : J) (hj : Membership.mem (w.mask i) j) : Membership.mem (S i) (w.lab j) :=
    (Finset.mem_filter.mp hj).2
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to mem f)
  refine Finset.prod_congr rfl (fun l hl => ?_)
  apply congrArg (fun s : Finset J => s.prod f)
  ext j
  by_cases he : w.lab j = l <;> simp [mask, he, hl]

/-- At order 4 modulo 8, even an inconsistent graph has at most one
component per label. This is a bound on their number, with no canonical map. -/
theorem component_bound (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    {k : Nat} (odd : N * b = 2 * (2 * k + 1)) (z : L)
    (a : w.Blocks U) (d : w.Blocks V) (p : Matching S) :
    Nat.card (w.Component p U V) <= Fintype.card L := by
  classical
  let q := Quot.mk (w.link p U V)
  have exists_rep (c : w.Component p U V) :
      Exists fun j => And (q j = c) (Not (Membership.mem (S j) z)) := by
    cases Quot.exists_rep c with
    | intro j hj =>
      by_cases h : Membership.mem (S j) z
      case neg => exact Exists.intro j (And.intro hj h)
      case pos =>
        have he : q j = q (p.val j) := Quot.sound (Or.inl rfl)
        refine Exists.intro (p.val j) (And.intro (he.symm.trans hj) ?_)
        rw [p.property.2, Finset.mem_compl, not_not]
        exact h
  choose r hr hz using exists_rep
  let v := Matching.orient p z (fun _ => false)
  let A := w.fill v U V
  let group (c : w.Component p U V) (l : L) :=
    (Finset.univ.filter (fun j => w.lab j = l)).prod (A (r c))
  refine card_le_of_products z group (fun i => S (r i)) ?_ hz ?_
  case refine_1 =>
    intro i l
    exact Submonoid.prod_mem _ (fun j _ => fill_sign v a d _ j)
  case refine_2 =>
    intro i j hij
    have diff : Not (q (r i) = q (r j)) := by rwa [hr, hr]
    unfold group
    rw [group_product, group_product w (r i) (A (r j)), <- Finset.prod_mul_distrib]
    have size := (w.mask_card pos rows (Matching.balanced p) (r i)).trans odd
    exact odd_product _ _ (fun t => Submonoid.mul_mem _ (fill_sign v a d _ t)
      (fill_sign v a d _ t)) size (cross_sum v a d _ _ diff)

theorem solution_bound (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    {k : Nat} (odd : N * b = 2 * (2 * k + 1)) (labs : Fintype.card L = 2 * N)
    (a : w.Blocks U) (d : w.Blocks V) (p : Matching S) :
    Nat.card (w.Solutions p U V) <= 2 ^ (2 * N) := by
  have labels : Nonempty L := Fintype.card_pos_iff.mp (by rw [labs]; omega)
  cases isEmpty_or_nonempty (w.Solutions p U V) with
  | inl empty => simp
  | inr sol =>
    let v := Classical.choice sol
    rw [solution_count pos rows a d v.property, <- labs]
    exact Nat.pow_le_pow_right (by decide) (component_bound pos rows odd
      (Classical.choice labels) a d p)

end Young.Witness
