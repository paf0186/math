module

public import NearMiss.Basic
import NearMiss.Invariance
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

/-! Rectangle reversals for sign matrices with matching Gram errors. -/

@[expose] public section
namespace NearMiss

open Finset

variable {n : Nat} {X : Mat n}

/-- Each row has at most one nonorthogonal partner among the other rows.
The inner product with that partner is 4 or -4. -/
def RowMatching (X : Mat n) : Prop :=
  forall i j, Ne i j -> Ne (rowDot X i j) 0 ->
    And (|rowDot X i j| = 4)
      (forall k, Ne i k -> Ne (rowDot X i k) 0 -> k = j)

theorem RowMatching.of_partner (p : Fin n -> Fin n)
    (hp : forall i j, Ne i j -> rowDot X i j = if j = p i then 4 else 0) :
    RowMatching X := by
  have partner (i j : Fin n) (hij : Ne i j) (hne : Ne (rowDot X i j) 0) :
      j = p i := by
    by_contra h
    exact hne (by rw [hp i j hij, ite_eq_right h])
  intro i j hij hne
  have hj := partner i j hij hne
  exact And.intro (by rw [hp i j hij, ite_eq_left hj]; decide)
    (fun k hik hk => (partner i k hik hk).trans hj.symm)

/-- Negate exactly the entries in the Cartesian product of R and C. -/
def reverseRect (X : Mat n) (R C : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j =>
    if And (Membership.mem R i) (Membership.mem C j) then -X i j else X i j

theorem IsSign.reverseRect (hX : IsSign X) (R C : Finset (Fin n)) :
    IsSign (NearMiss.reverseRect X R C) := by
  intro i j
  simp only [NearMiss.reverseRect, Matrix.of_apply]
  split
  case isTrue => rcases hX i j with h | h <;> simp [h]
  case isFalse => exact hX i j

private theorem reverseRect_transpose (X : Mat n) (R C : Finset (Fin n)) :
    (reverseRect X R C).transpose = reverseRect X.transpose C R := by
  ext i j
  simp [reverseRect, and_comm]

private theorem RowMatching.dot (hr : RowMatching X) {i j : Fin n} (h : Ne i j) :
    Or (rowDot X i j = 0) (Or (rowDot X i j = 4) (rowDot X i j = -4)) := by
  by_cases h0 : rowDot X i j = 0
  case pos => exact Or.inl h0
  have ha := (hr i j h h0).1
  rw [abs_eq (by decide : (0 : Int) <= 4)] at ha
  exact Or.inr ha

/-- Contribution from a block of ordered pairs of rows. -/
private def block (X : Mat n) (A B : Finset (Fin n)) : Int :=
  A.sum fun i => B.sum fun j => rowDot X i j ^ 2

private theorem block_comm (X : Mat n) (A B : Finset (Fin n)) :
    block X A B = block X B A := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [rowDot_comm X j i]

private theorem block_le_left (hr : RowMatching X) {A B : Finset (Fin n)}
    (hd : Disjoint A B) : block X A B <= 16 * A.card := by
  have bound (i : Fin n) (hi : Membership.mem A i) :
      (B.sum fun j => rowDot X i j ^ 2) <= 16 := by
    have hne (j : Fin n) (hj : Membership.mem B j) : Ne i j :=
      fun e => disjoint_left.mp hd hi (by rwa [e])
    by_cases h : Exists fun j => And (Membership.mem B j) (Ne (rowDot X i j) 0)
    case pos =>
      let j := h.choose
      have hj : Membership.mem B j := h.choose_spec.1
      have hn : Ne (rowDot X i j) 0 := h.choose_spec.2
      rw [sum_eq_single_of_mem j hj]
      case _ => rcases hr.dot (hne j hj) with he | he | he <;> rw [he] <;> decide
      case _ =>
        intro k hk hkj
        have hz : rowDot X i k = 0 :=
          Classical.byContradiction fun hk0 => hkj ((hr i j (hne j hj) hn).2 k (hne k hk) hk0)
        simp [hz]
    case neg =>
      rw [sum_eq_zero]
      case _ => decide
      case _ =>
        intro j hj
        have hz : rowDot X i j = 0 := by
          by_contra hj0
          exact h (Exists.intro j (And.intro hj hj0))
        simp [hz]
  calc
    block X A B <= A.sum (fun _ => (16 : Int)) := sum_le_sum bound
    _ = 16 * A.card := by simp [mul_comm]

private theorem block_le (hr : RowMatching X) {A B : Finset (Fin n)}
    (hd : Disjoint A B) : block X A B <= 16 * min (A.card : Int) B.card := by
  have h1 := block_le_left hr hd
  have h2 := block_le_left hr hd.symm
  rw [block_comm X B A] at h2
  omega

private theorem block_univ (X : Mat n) (R A : Finset (Fin n)) :
    block X univ A = block X R A + block X (compl R) A :=
  (sum_add_sum_compl R _).symm

private theorem E_blocks (hX : IsSign X) (R : Finset (Fin n)) :
    E X = block X R R + block X (compl R) (compl R) +
      2 * block X R (compl R) - univ.sum (fun _ : Fin n => (n : Int) ^ 2) := by
  rw [E, offDiag_eq]
  simp_rw [hX.rowDot_self]
  change block X univ univ - _ = _
  rw [block_univ X R univ, block_comm X R univ, block_univ X R R,
    block_comm X (compl R) univ, block_univ X R (compl R), block_comm X (compl R) R]
  ring

private theorem block_same (X : Mat n) (R C A : Finset (Fin n))
    (hs : forall i, Membership.mem A i -> forall j, Membership.mem A j ->
      Iff (Membership.mem R i) (Membership.mem R j)) :
    block (reverseRect X R C) A A = block X A A := by
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply congrArg (fun x : Int => x ^ 2)
  apply sum_congr rfl
  intro c _
  simp only [reverseRect, Matrix.of_apply, hs i hi j hj]
  split <;> simp

private theorem E_le_of_block (hX : IsSign X) (R C : Finset (Fin n))
    (hb : block X R (compl R) <= block (reverseRect X R C) R (compl R)) :
    E X <= E (reverseRect X R C) := by
  have h1 := block_same X R C R (fun _ hi _ hj => iff_of_true hi hj)
  have h2 := block_same X R C (compl R)
    (fun _ hi _ hj => iff_of_false (mem_compl.mp hi) (mem_compl.mp hj))
  rw [E_blocks hX R, E_blocks (hX.reverseRect R C) R, h1, h2]
  omega

private theorem area_le_sum {A B : Finset (Fin n)} (f : Fin n -> Fin n -> Int)
    (k : Int) (h : forall i, Membership.mem A i -> forall j, Membership.mem B j ->
      k <= f i j) :
    k * (A.card : Int) * B.card <= A.sum (fun i => B.sum (f i)) := by
  calc
    _ = A.sum (fun _ => B.sum fun _ => k) := by simp; ring
    _ <= _ := sum_le_sum fun i hi => sum_le_sum (h i hi)

/- For a product of signs, the correction for two negative entries is
a multiple of four. This lets us read the residue of a partial dot
product from the negative counts of the two rows separately. -/
private def negBit (x : Int) : Int := if x = -1 then 1 else 0

private def negatives (X : Mat n) (C : Finset (Fin n)) (i : Fin n) : Int :=
  C.sum fun c => negBit (X i c)

private theorem partial_dot (hX : IsSign X) (C : Finset (Fin n)) (i j : Fin n) :
    Exists fun z : Int => (C.sum fun c => X i c * X j c) =
      (C.card : Int) - 2 * (negatives X C i + negatives X C j) + 4 * z := by
  refine Exists.intro (C.sum fun c => negBit (X i c) * negBit (X j c)) ?_
  have h (c : Fin n) : X i c * X j c =
      1 - 2 * (negBit (X i c) + negBit (X j c)) + 4 * (negBit (X i c) * negBit (X j c)) := by
    rcases hX i c with hi | hi <;> rcases hX j c with hj | hj <;>
      rw [hi, hj] <;> decide
  simp_rw [h]
  simp [negatives, sum_add_distrib, sum_sub_distrib, <- mul_sum]

private theorem cross_dot (hX : IsSign X) {R C : Finset (Fin n)} {i j : Fin n}
    (hi : Membership.mem R i) (hj : Membership.mem (compl R) j) :
    Exists fun z : Int => rowDot (reverseRect X R C) i j =
      rowDot X i j - 2 * (C.card : Int) + 4 * (negatives X C i + negatives X C j) + 8 * z := by
  have identity : rowDot (reverseRect X R C) i j =
      rowDot X i j - 2 * (C.sum fun c => X i c * X j c) := by
    unfold rowDot
    rw [<- sum_add_sum_compl C, <- sum_add_sum_compl C (fun c => X i c * X j c)]
    have h1 : (C.sum fun c => reverseRect X R C i c * reverseRect X R C j c) =
        -(C.sum fun c => X i c * X j c) := by
      rw [<- sum_neg_distrib]
      exact sum_congr rfl fun c hc => by simp [reverseRect, hi, mem_compl.mp hj, hc]
    have h2 : ((compl C).sum fun c => reverseRect X R C i c * reverseRect X R C j c) =
        (compl C).sum fun c => X i c * X j c :=
      sum_congr rfl fun c hc => by simp [reverseRect, mem_compl.mp hc]
    rw [h1, h2]
    ring
  cases partial_dot hX C i j with
  | intro z hz =>
    refine Exists.intro (-z) ?_
    rw [identity, hz]
    ring

/-- Two distinct rows have even dot product, so the order is even.
This rules out a singleton complement when the row set has even size. -/
private theorem order_even (hn : 8 <= n) (hX : IsSign X) (hr : RowMatching X) :
    n % 2 = 0 := by
  let i : Fin n := Fin.mk 0 (by omega)
  let j : Fin n := Fin.mk 1 (by omega)
  have hij : Ne i j := by simp [i, j]
  have hm := hr.dot hij
  cases partial_dot hX univ i j with
  | intro z hz =>
    rw [card_univ, Fintype.card_fin] at hz
    unfold rowDot at hm
    omega

private theorem min_area {x y k : Int} (hx : 0 <= x) (hy : 0 <= y)
    (hk : 0 <= k) (h : Or (k <= x) (k <= y)) :
    k * min x y <= x * y := by
  rcases h with h | h
  case inl => exact mul_le_mul h (min_le_right _ _) (by omega) hx
  case inr =>
    rw [mul_comm k]
    exact mul_le_mul (min_le_left _ _) h hk hx

private theorem cross_ne {R : Finset (Fin n)} {i j : Fin n}
    (hi : Membership.mem R i) (hj : Membership.mem (compl R) j) : Ne i j :=
  fun e => mem_compl.mp hj (by rwa [<- e])

private theorem square_lower {y k : Int} (hk : 0 <= k) (h : Or (y <= -k) (k <= y)) :
    k ^ 2 <= y ^ 2 := by
  rcases h with h | h
  case inl =>
    have hy : k <= -y := by omega
    rw [<- neg_sq y, pow_two, pow_two]
    exact mul_le_mul hy hy hk (by omega)
  case inr =>
    rw [pow_two, pow_two]
    exact mul_le_mul h h hk (by omega)

/-- An odd number of reversed columns makes every dot across the cut
congruent to two modulo four. -/
private theorem odd_columns (hn : 8 <= n) (hX : IsSign X) (hr : RowMatching X)
    (R C : Finset (Fin n)) (ho : C.card % 2 = 1) :
    E X <= E (reverseRect X R C) := by
  apply E_le_of_block hX
  have hcard := card_add_card_compl R
  rw [Fintype.card_fin] at hcard
  have area := min_area (Int.natCast_nonneg R.card) (Int.natCast_nonneg (compl R).card)
    (k := 4) (by decide) (by omega)
  have old := block_le (A := R) hr disjoint_compl_right
  have new : 4 * (R.card : Int) * (compl R).card <= block (reverseRect X R C) R (compl R) := by
    apply area_le_sum
    intro i hi j hj
    have hm := hr.dot (cross_ne hi hj)
    cases cross_dot (C := C) hX hi hj with
    | intro z hz =>
      exact square_lower (k := 2) (by decide) (by omega)
  rw [mul_assoc] at new
  omega

/- When both sides of the row cut have size at least two, the two
rectangles of changed parity together contain at least twice as many
pairs as they can contain matched pairs. A single cell can fail this
bound by one, in which case the other rectangle has a side of length
at least three and the other side is nonempty. -/
private theorem ordinary_area {x y : Int} (hx : 0 <= x) (hy : 0 <= y)
    (h : Not (And (x = 1) (y = 1))) : 2 * min x y <= x * y := by
  by_cases h0 : Or (x = 0) (y = 0)
  case pos =>
    have := Int.mul_nonneg hx hy
    omega
  exact min_area hx hy (by decide) (by omega)

private theorem extra_area {x y : Int} (hx : 1 <= x) (hy : 1 <= y)
    (h : 6 <= x + y) : 2 * min x y + 1 <= x * y := by
  have := min_area (x := x) (y := y) (k := 3) (by omega) (by omega) (by decide) (by omega)
  omega

private theorem paired_area {a b c d : Int}
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hd : 0 <= d)
    (hr : 2 <= a + c) (hs : 2 <= b + d) (hn : 8 <= a + b + c + d) :
    2 * (min a b + min c d) <= a * b + c * d := by
  by_cases h1 : And (a = 1) (b = 1)
  case pos =>
    have := extra_area (x := c) (y := d) (by omega) (by omega) (by omega)
    rw [h1.1, h1.2]
    omega
  by_cases h2 : And (c = 1) (d = 1)
  case pos =>
    have := extra_area (x := a) (y := b) (by omega) (by omega) (by omega)
    rw [h2.1, h2.2]
    omega
  have := ordinary_area ha hb h1
  have := ordinary_area hc hd h2
  omega

/-- A change divisible by eight cannot reduce the square of 0, 4 or -4. -/
private theorem same_bit (hX : IsSign X) (hr : RowMatching X)
    {R C : Finset (Fin n)} (he : C.card % 2 = 0) {i j : Fin n}
    (hi : Membership.mem R i) (hj : Membership.mem (compl R) j)
    (hp : (negatives X C i + negatives X C j - (C.card : Int) / 2) % 2 = 0) :
    rowDot X i j ^ 2 <= rowDot (reverseRect X R C) i j ^ 2 := by
  cases cross_dot (C := C) hX hi hj with
  | intro z hz =>
    rcases hr.dot (cross_ne hi hj) with hm | hm | hm
    case inl => rw [hm, zero_pow (by decide : Ne (2 : Nat) 0)]; exact sq_nonneg _
    all_goals
      rw [hm]
      exact square_lower (k := 4) (by decide) (by omega)

/-- A change congruent to four modulo eight forces one of the old and
new dots to have magnitude at least four. -/
private theorem changed_bit (hX : IsSign X) (hr : RowMatching X)
    {R C : Finset (Fin n)} (he : C.card % 2 = 0) {i j : Fin n}
    (hi : Membership.mem R i) (hj : Membership.mem (compl R) j)
    (hp : (negatives X C i + negatives X C j - (C.card : Int) / 2) % 2 = 1) :
    16 <= rowDot X i j ^ 2 + rowDot (reverseRect X R C) i j ^ 2 := by
  rcases hr.dot (cross_ne hi hj) with hm | hm | hm
  case inl =>
    cases cross_dot (C := C) hX hi hj with
    | intro z hz =>
      rw [hm, zero_pow (by decide : Ne (2 : Nat) 0), zero_add]
      exact square_lower (k := 4) (by decide) (by omega)
  all_goals
    rw [hm]
    exact le_add_of_nonneg_right (sq_nonneg _)

private theorem block_partition (X : Mat n) (A B : Finset (Fin n))
    (p q : Fin n -> Prop) [DecidablePred p] [DecidablePred q] :
    block X A B =
      block X (A.filter p) (B.filter q) +
      block X (A.filter (fun i => Not (p i))) (B.filter (fun j => Not (q j))) +
      block X (A.filter p) (B.filter (fun j => Not (q j))) +
      block X (A.filter (fun i => Not (p i))) (B.filter q) := by
  have split_right (S : Finset (Fin n)) :
      block X S (B.filter q) + block X S (B.filter (fun j => Not (q j))) =
        block X S B := by
    unfold block
    rw [<- sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_filter_add_sum_filter_not B q _
  have split_left : block X (A.filter p) B + block X (A.filter (fun i => Not (p i))) B =
      block X A B := sum_filter_add_sum_filter_not A p _
  have h1 := split_right (A.filter p)
  have h2 := split_right (A.filter (fun i => Not (p i)))
  omega

private theorem even_columns (hn : 8 <= n) (hX : IsSign X) (hr : RowMatching X)
    (R C : Finset (Fin n)) (he : C.card % 2 = 0)
    (hr1 : 2 <= R.card) (hr2 : 2 <= (compl R).card) :
    E X <= E (reverseRect X R C) := by
  apply E_le_of_block hX
  let Y := reverseRect X R C
  let S := compl R
  -- The change divided by four is odd exactly when p i and q j agree.
  -- These pairs form A x B and D x F. On each of them the old and
  -- new squared dots sum to at least sixteen.
  let p := fun i => negatives X C i % 2 = 0
  let q := fun j => (negatives X C j - (C.card : Int) / 2) % 2 = 1
  let A := R.filter p
  let B := S.filter q
  let D := R.filter (fun i => Not (p i))
  let F := S.filter (fun j => Not (q j))
  have bound (U V : Finset (Fin n)) (hu : U <= R) (hv : V <= S)
      (h : forall i, Membership.mem U i -> forall j, Membership.mem V j ->
        Iff (p i) (q j)) :
      16 * (U.card : Int) * V.card <= block X U V + block Y U V := by
    unfold block
    simp only [<- sum_add_distrib]
    apply area_le_sum
    intro i hi j hj
    have hiff := h i hi j hj
    unfold p q at hiff
    exact changed_bit hX hr he (hu hi) (hv hj) (by omega)
  have stable (U V : Finset (Fin n)) (hu : U <= R) (hv : V <= S)
      (h : forall i, Membership.mem U i -> forall j, Membership.mem V j ->
        Iff (p i) (Not (q j))) :
      block X U V <= block Y U V := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    have hiff := h i hi j hj
    unfold p q at hiff
    exact same_bit hX hr he (hu hi) (hv hj) (by omega)
  have ha : A <= R := filter_subset _ _
  have hb : B <= S := filter_subset _ _
  have hd : D <= R := filter_subset _ _
  have hf : F <= S := filter_subset _ _
  have ab := bound A B ha hb fun _ hi _ hj =>
    iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have df := bound D F hd hf fun _ hi _ hj =>
    iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have af := stable A F ha hf fun _ hi _ hj =>
    iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have db := stable D B hd hb fun _ hi _ hj =>
    iff_of_false (mem_filter.mp hi).2 (not_not.mpr (mem_filter.mp hj).2)
  have oldAB := block_le hr (Disjoint.mono ha hb disjoint_compl_right)
  have oldDF := block_le hr (Disjoint.mono hd hf disjoint_compl_right)
  have area : 2 * (min (A.card : Int) B.card + min (D.card : Int) F.card) <=
      (A.card : Int) * B.card + (D.card : Int) * F.card := by
    have h1 : A.card + D.card = R.card := card_filter_add_card_filter_not p
    have h2 : B.card + F.card = S.card := card_filter_add_card_filter_not q
    have h3 : R.card + S.card = n := (card_add_card_compl R).trans (Fintype.card_fin n)
    change 2 <= S.card at hr2
    exact paired_area (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by omega) (by omega) (by omega)
  -- Their combined area bounds twice the number of old nonzero dots.
  -- Thus the new total on these pairs is at least the old total.
  change block X R S <= block Y R S
  rw [block_partition X R S p q, block_partition Y R S p q]
  change block X A B + block X D F + block X A F + block X D B <=
    block Y A B + block Y D F + block Y A F + block Y D B
  rw [mul_assoc] at ab df
  omega

/-- For order at least eight, if both Gram errors are signed submatchings
of weight four, no rectangle reversal strictly reduces the Gram error. -/
theorem E_le_reverseRect (hn : 8 <= n) (hX : IsSign X) (hr : RowMatching X)
    (hc : RowMatching X.transpose) (R C : Finset (Fin n)) :
    E X <= E (reverseRect X R C) := by
  by_cases ho : C.card % 2 = 1
  case pos => exact odd_columns hn hX hr R C ho
  by_cases ht : R.card % 2 = 1
  case pos =>
    rw [<- E_transpose hX, <- E_transpose (hX.reverseRect R C), reverseRect_transpose]
    exact odd_columns hn hX.transpose hc C R ht
  by_cases h1 : R.card = 0
  case pos =>
    apply E_le_of_block hX
    simp [block, card_eq_zero.mp h1]
  by_cases h2 : (compl R).card = 0
  case pos =>
    apply E_le_of_block hX
    simp [block, card_eq_zero.mp h2]
  have he := order_even hn hX hr
  have hcard := card_add_card_compl R
  rw [Fintype.card_fin] at hcard
  exact even_columns hn hX hr R C (by omega) (by omega) (by omega)

theorem gramError_le_reverseRect (hn : 8 <= n) (hX : IsSign X) (hr : RowMatching X)
    (hc : RowMatching X.transpose) (R C : Finset (Fin n)) :
    gramError X <= gramError (reverseRect X R C) := by
  rw [<- E_eq_gramError hX, <- E_eq_gramError (hX.reverseRect R C)]
  exact E_le_reverseRect hn hX hr hc R C

end NearMiss
