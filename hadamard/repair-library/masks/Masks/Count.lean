import Masks.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-! Two records of signed cells determine the entire difference. -/

namespace Masks
noncomputable section
open Finset

variable {n r d t : Nat} {D E H Y : Mat n} {I J : Finset (Fin n)}

@[simp] theorem mem_cells {p : Cell n} :
    Membership.mem (cells D) p <-> Ne (D p.1 p.2) 0 := by
  simp [cells]

@[simp] theorem delta_apply (i j : Fin n) :
    delta H Y i j = (H i j - Y i j) / 2 := rfl

theorem cells_transpose (D : Mat n) :
    cells D.transpose = (cells D).image Prod.swap := by
  ext p
  constructor
  . intro hp
    exact mem_image.mpr (Exists.intro p.swap (And.intro (mem_cells.mpr
      ((mem_cells (D := D.transpose) (p := p)).mp hp)) rfl))
  . intro hp
    cases mem_image.mp hp
    rename_i q pair
    cases pair
    rename_i hq hqp
    subst p
    exact mem_cells.mpr ((mem_cells (D := D) (p := q)).mp hq)

@[simp] theorem card_cells_transpose (D : Mat n) :
    (cells D.transpose).card = (cells D).card := by
  rw [cells_transpose, card_image_of_injective _ Prod.swap_injective]

theorem delta_transpose (H Y : Mat n) :
    delta H.transpose Y.transpose = (delta H Y).transpose := rfl

def Signed (D : Mat n) : Prop :=
  forall i j, Ne (D i j) 0 -> D i j = 1 \/ D i j = -1

theorem delta_signed (h : H.IsHadamard) (g : Y.IsHadamard) :
    Signed (delta H Y) := by
  have sign {X : Mat n} (a : X.IsHadamard) (i j : Fin n) :
      X i j = 1 \/ X i j = -1 :=
    sq_eq_one_iff.mp (by simpa [sq] using (a.apply_mem i j).1)
  intro i j
  rcases sign h i j with hi | hi <;> rcases sign g i j with hj | hj <;>
    norm_num [hi, hj]

theorem Signed.transpose (hs : Signed D) : Signed D.transpose :=
  fun i j => hs j i

/-- The nonzero cells of selected rows, with a bit for the sign. -/
abbrev Letter (n : Nat) := Prod (Cell n) Bool

def letters (D : Mat n) (I : Finset (Fin n)) : Finset (Letter n) :=
  (rowCells D I).image fun p => (p, decide (D p.1 p.2 = 1))

theorem mem_letters {i j : Fin n} {b : Bool} :
    Membership.mem (letters D I) ((i,j), b) <->
    (Ne (D i j) 0 /\ Membership.mem I i) /\ decide (D i j = 1) = b := by
  simp [letters, rowCells]

theorem letter_value (hd : Signed D) (he : Signed E)
    (eq : letters D I = letters E J) {i j : Fin n}
    (hi : Membership.mem I i) (hn : Ne (D i j) 0) :
    Membership.mem J i /\ D i j = E i j := by
  have hm := (mem_letters (D := D) (I := I)).mpr
    (And.intro (And.intro hn hi) rfl)
  rw [eq, mem_letters] at hm
  refine And.intro hm.1.2 ?_
  rcases hd i j hn with a|a <;> rcases he i j hm.1.1 with b|b <;>
    norm_num [a,b] at hm <;> norm_num [a,b]

/-- Each basis row has a nonzero letter, so the record gives its index. -/
theorem recorded_row (hd : Signed D) (he : Signed E) (bi : RowBasis D I)
    (eq : letters D I = letters E J) (i : I) :
    D i.val = E i.val := by
  have nz : exists j, Ne (D i.val j) 0 := by
    by_contra! h
    exact bi.1.ne_zero i (funext h)
  cases nz
  rename_i k hk
  have hi := (letter_value hd he eq i.property hk).1
  funext j
  by_cases h : D i.val j = 0
  . by_cases g : E i.val j = 0
    . exact h.trans g.symm
    . exact (letter_value he hd eq.symm hi g).2.symm
  . exact (letter_value hd he eq i.property h).2

theorem RowBasis.expand (bi : RowBasis D I) (i : Fin n) :
    exists c : I -> Real, forall j,
      Finset.univ.sum (fun k : I => c k * D k.val j) = D i j := by
  cases (Submodule.mem_span_range_iff_exists_fun Real).mp (bi.2 i)
  rename_i c hc
  refine Exists.intro c (fun j => ?_)
  simpa [Finset.sum_apply] using congrFun hc j

/-- The row expansion of D and column expansion of E agree at the crossing. -/
theorem reconstruct (bi : RowBasis D I) (bj : RowBasis E.transpose J)
    (hr : forall i : I, D i.val = E i.val)
    (hc : forall j : J, E.transpose j.val = D.transpose j.val) : D = E := by
  ext i j
  cases bi.expand i
  rename_i u hu
  cases bj.expand j
  rename_i v hv
  have ve (k : Fin n) : univ.sum (fun l : J => v l * E k l.val) = E k j := hv k
  have cv (k : Fin n) (l : J) : E k l.val = D k l.val := congrFun (hc l) k
  calc
    D i j = univ.sum (fun k : I => u k * D k.val j) := (hu j).symm
    _ = univ.sum (fun k : I => univ.sum (fun l : J =>
        u k * (v l * D k.val l.val))) := by
      apply sum_congr rfl
      intro k _
      rw [hr k, <- ve k.val, mul_sum]
    _ = univ.sum (fun l : J => v l * E i l.val) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [cv, <- hu l.val, mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = E i j := ve i

/-- A fixed length record with optional blank positions. -/
def Lists {A : Type} (w : Fin t -> Option A) (s : Finset A) : Prop :=
  forall a, Membership.mem s a <-> exists i, w i = some a

theorem list_exists {A : Type} (s : Finset A) (h : s.card <= t) :
    exists w : Fin t -> Option A, Lists w s := by
  cases Function.Embedding.nonempty_of_card_le
    (show Fintype.card s <= Fintype.card (Fin t) by simpa)
  rename_i e
  let f := fun x : s => some x.val
  let g := fun _ : Fin t => (none : Option A)
  refine Exists.intro (Function.extend e f g) (fun a => Iff.intro ?_ ?_)
  . intro ha
    let x : s := Subtype.mk a ha
    exact Exists.intro (e x) (e.injective.extend_apply f g x)
  . intro hw
    cases hw
    rename_i i hi
    by_cases hx : exists x, e x = i
    . cases hx
      rename_i x ex
      subst i
      rw [e.injective.extend_apply] at hi
      rw [<- (Option.some.inj hi : x.val = a)]
      exact x.property
    . rw [Function.extend_apply' f g i hx] at hi
      contradiction

theorem Lists.unique {A : Type} {w : Fin t -> Option A} {s u : Finset A}
    (hs : Lists w s) (hu : Lists w u) : s = u :=
  Finset.ext fun a => (hs a).trans (hu a).symm


abbrev Word (n t : Nat) := Fin t -> Option (Letter n)
abbrev Code (n t : Nat) := Prod (Word n t) (Word n t)

def Records (D : Mat n) (w : Code n t) : Prop :=
  Signed D /\
    (exists I, RowBasis D I /\ Lists w.1 (letters D I)) /\
    (exists J, RowBasis D.transpose J /\ Lists w.2 (letters D.transpose J))

theorem Records.unique {w : Code n t} (h : Records D w) (g : Records E w) :
    D = E := by
  cases h.2.1
  rename_i I hi
  cases h.2.2
  rename_i J hj
  cases g.2.1
  rename_i K hk
  cases g.2.2
  rename_i L hl
  exact reconstruct hi.1 hl.1
    (recorded_row h.1 g.1 hi.1 (hi.2.unique hk.2))
    (recorded_row g.1.transpose h.1.transpose hl.1 (hl.2.unique hj.2))

theorem Records.pos {w : Code n t} (h : Records D w) (hD : Ne D 0) : 0 < t := by
  cases h.2.1
  rename_i I hi
  by_contra! hz
  apply hD
  ext i j
  cases hi.1.expand i
  rename_i c hc
  rw [<- hc j, Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  have ha : D k.val j = 0 := by
    by_contra hn
    have hm := mem_letters.mpr (And.intro (And.intro hn k.property) rfl)
    cases (hi.2 _).mp hm
    rename_i m _
    exact (Nat.not_lt_zero _) (lt_of_lt_of_le m.isLt hz)
  rw [ha, mul_zero]

/-- Apply the same row result twice. The label sets need not be intervals. -/
theorem sparse_bases (hb : SparseRows) (hn : 0 < n)
    (h : H.IsHadamard) (g : Y.IsHadamard) {R C : Finset (Fin n)}
    (hc : cells (delta H Y) <= R.product C) :
    (exists I, RowBasis (delta H Y) I /\
      n * (rowCells (delta H Y) I).card <= C.card * (cells (delta H Y)).card) /\
    (exists J, RowBasis (delta H Y).transpose J /\
      n * (rowCells (delta H Y).transpose J).card <= R.card * (cells (delta H Y)).card) := by
  refine And.intro (hb H Y R C hn h g hc) ?_
  have hs : cells (delta H.transpose Y.transpose) <= C.product R := by
    rw [delta_transpose, cells_transpose]
    intro p hp
    cases mem_image.mp hp
    rename_i q hq
    rw [<- hq.2]
    exact mem_product.mpr (mem_product.mp (hc hq.1)).symm
  simpa only [delta_transpose, card_cells_transpose] using
    hb H.transpose Y.transpose C R hn h.transpose g.transpose hs

def IsDifference (R C : Finset (Fin n)) (d : Nat) (D : Mat n) : Prop :=
  (cells D).card = d /\ cells D <= R.product C /\
    exists H Y : Mat n, H.IsHadamard /\ Y.IsHadamard /\ D = delta H Y

theorem record_exists (hb : SparseRows) (hn : 0 < n) {R C : Finset (Fin n)}
    (hr : R.card = r) (hc : C.card = r) (hd : IsDifference R C d D) :
    exists w : Code n (r * d / n), Records D w := by
  cases hd.2.2
  rename_i H hx
  cases hx
  rename_i Y hy
  have e := hy.2.2
  subst D
  have hp := sparse_bases hb hn hy.1 hy.2.1 hd.2.1
  cases hp.1
  rename_i I hi
  cases hp.2
  rename_i J hj
  have a : (letters (delta H Y) I).card <= r * d / n := by
    apply le_trans card_image_le
    apply (Nat.le_div_iff_mul_le hn).mpr
    simpa only [mul_comm _ n, hc, hd.1] using hi.2
  have b : (letters (delta H Y).transpose J).card <= r * d / n := by
    apply le_trans card_image_le
    apply (Nat.le_div_iff_mul_le hn).mpr
    simpa only [mul_comm _ n, hr, hd.1] using hj.2
  cases list_exists _ a
  rename_i u hu
  cases list_exists _ b
  rename_i v hv
  exact Exists.intro (u,v) (And.intro (delta_signed hy.1 hy.2.1)
    (And.intro (Exists.intro I (And.intro hi.1 hu)) (Exists.intro J (And.intro hj.1 hv))))

theorem card_code (n t : Nat) :
    Fintype.card (Code n t) = (2 * n^2 + 1) ^ (2 * t) := by
  simp only [Code, Fintype.card_prod, Word, Fintype.card_fun, Fintype.card_option,
    Letter, Cell, Fintype.card_bool, Fintype.card_fin, two_mul, pow_add, sq]
  ring

/-- Any family of distinct signed differences of the specified weight. -/
theorem count_differences {A : Type} [Fintype A] (hb : SparseRows) (hn : 0 < n)
    {R C : Finset (Fin n)} (hr : R.card = r) (hc : C.card = r)
    (f : A -> Mat n) (hf : Function.Injective f)
    (hd : forall i, IsDifference R C d (f i)) :
    Fintype.card A <= (2 * n^2 + 1) ^ (2 * (r * d / n)) := by
  choose w hw using fun i => record_exists hb hn hr hc (hd i)
  rw [<- card_code]
  apply Fintype.card_le_of_injective w
  intro i j h
  apply hf
  have hi := hw i
  rw [h] at hi
  exact hi.unique (hw j)

end
end Masks
