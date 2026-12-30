import Masks.Existence
import Switch.Maximum

/-! Row confinement for trades, using Farrell 2612.11583, Section 3. -/

namespace Masks

open Finset Matrix

noncomputable section

variable {n : Nat} {H Y : Mat n}

/-- Number of differing entries outside the fixed hole set. -/
def visibleDistance (M : Mask n) (H Y : Mat n) : Nat :=
  (cells (delta H Y) \ M).card

theorem mem_cells_delta {p : Cell n} :
    Membership.mem (cells (delta H Y)) p <-> Ne (H p.1 p.2) (Y p.1 p.2) := by
  simp [div_eq_zero_iff, sub_eq_zero]

private def complexMatrix (H : Mat n) : Switch.Weighing.MatC n :=
  Matrix.of fun i j => (H i j : Complex)

private theorem weighing (hn : 0 < n) (hH : H.IsHadamard) :
    Switch.Weighing.W (complexMatrix H) n where
  pos := hn
  entry i j := by
    have hs : H i j = 1 \/ H i j = -1 :=
      sq_eq_one_iff.mp (by simpa [sq] using (hH.apply_mem i j).1)
    right
    rcases hs with h | h <;> simp [complexMatrix, Switch.Weighing.U, h]
  orth i j := by
    have h := congrArg (fun A : Mat n => A i j) hH.mul_conjTranspose
    have he : univ.sum (fun p => H i p * H j p) = if i = j then (n : Real) else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite, smul_eq_mul] using h
    calc
      Switch.Weighing.gram (complexMatrix H) i j univ =
          ((univ.sum (fun p => H i p * H j p) : Real) : Complex) := by
        simp [Switch.Weighing.gram, complexMatrix]
      _ = _ := by rw [he]; split <;> simp

private def rowSize (T : Mask n) (i : Fin n) : Nat :=
  (T.filter fun p => p.1 = i).card

private theorem row_filter_eq (i : Fin n) :
    ((cells (delta H Y)).filter fun p => p.1 = i) =
      (Switch.Weighing.changes (complexMatrix H) (complexMatrix Y) i).map
        (Function.Embedding.mk (fun j => (i, j)) (fun _ _ e => congrArg Prod.snd e)) := by
  ext p
  constructor
  . cases p with
    | mk k j =>
      intro hp
      have h := mem_filter.mp hp
      have hk : k = i := h.2
      subst k
      exact mem_map.mpr (Exists.intro j (And.intro (Switch.Weighing.change.mpr (by
        simpa [complexMatrix] using mem_cells_delta.mp h.1)) rfl))
  . intro hp
    cases mem_map.mp hp
    rename_i j hj
    have he := hj.2
    subst p
    exact mem_filter.mpr (And.intro (mem_cells_delta.mpr (by
      change Ne (H i j) (Y i j)
      simpa [complexMatrix] using Switch.Weighing.change.mp hj.1)) rfl)

private theorem active_eq :
    Switch.Weighing.active (complexMatrix H) (complexMatrix Y) =
      (cells (delta H Y)).image Prod.fst := by
  ext i
  constructor
  . intro hi
    cases Switch.Weighing.act.mp hi
    rename_i j hj
    exact mem_image_of_mem _ (mem_cells_delta.mpr (by
      simpa [complexMatrix] using Switch.Weighing.change.mp hj) :
        Membership.mem (cells (delta H Y)) (i, j))
  . intro hi
    cases mem_image.mp hi
    rename_i p hp
    have he := hp.2
    subst i
    exact Switch.Weighing.moved (Switch.Weighing.change.mpr (by
      simpa [complexMatrix] using mem_cells_delta.mp hp.1))

private theorem row_size_bound (hn : 0 < n) (hH : H.IsHadamard) (hY : Y.IsHadamard)
    {i : Fin n} (hi : Membership.mem ((cells (delta H Y)).image Prod.fst) i) :
    n <= ((cells (delta H Y)).image Prod.fst).card * rowSize (cells (delta H Y)) i := by
  have hi' : Membership.mem (Switch.Weighing.active (complexMatrix H) (complexMatrix Y)) i := by
    rwa [active_eq]
  simpa [active_eq, rowSize, row_filter_eq] using
    (Switch.Weighing.row_estimate (weighing hn hH) (weighing hn hY) hi').1

theorem distance_card_ge_order (hn : 0 < n) (hH : H.IsHadamard) (hY : Y.IsHadamard)
    (hne : Ne H Y) : n <= (cells (delta H Y)).card := by
  have hcomplex : Ne (complexMatrix H) (complexMatrix Y) := by
    intro he
    apply hne
    ext i j
    exact Complex.ofReal_injective (congrArg (fun A : Switch.Weighing.MatC n => A i j) he)
  have he := Switch.Weighing.lower (weighing hn hH) (weighing hn hY) hcomplex
  refine he.trans_eq ?_
  calc
    Switch.Weighing.distance (complexMatrix H) (complexMatrix Y) =
        univ.sum (rowSize (cells (delta H Y))) := by
      exact sum_congr rfl (fun i _ => by rw [rowSize, row_filter_eq, card_map])
    _ = (cells (delta H Y)).card := by
      change univ.sum (fun i => ((cells (delta H Y)).filter fun p => p.1 = i).card) = _
      simpa using sum_card_fiberwise_eq_card_filter (cells (delta H Y)) univ Prod.fst

private theorem row_confinement (hn : 0 < n) (hH : H.IsHadamard) (hY : Y.IsHadamard)
    {M : Mask n} {R C : Finset (Fin n)} {l : Nat} (hM : M <= R.product C)
    (hvis : l * visibleDistance M H Y + n < l * n) :
    ((cells (delta H Y)).image Prod.fst).card <= l * R.card := by
  let T := cells (delta H Y)
  let A := T.image Prod.fst
  let B := A \ R
  change A.card <= l * R.card
  have hSum : B.card * n <= A.card * visibleDistance M H Y := by
    have h := sum_le_sum (s := B) (f := fun _ => n)
      (g := fun i => A.card * rowSize (T \ M) i) (fun i hi => by
        have hi' := mem_sdiff.mp hi
        have he : (T \ M).filter (fun p => p.1 = i) = T.filter (fun p => p.1 = i) := by
          ext p
          simp only [mem_filter, mem_sdiff]
          constructor
          . intro h
            exact And.intro h.1.1 h.2
          . intro h
            refine And.intro (And.intro h.1 ?_) h.2
            intro hm
            apply hi'.2
            rw [<- h.2]
            exact (mem_product.mp (hM hm)).1
        simpa [rowSize, he] using row_size_bound hn hH hY hi'.1)
    rw [sum_const, smul_eq_mul, <- mul_sum] at h
    have he : B.sum (rowSize (T \ M)) = ((T \ M).filter fun p => Membership.mem B p.1).card :=
      sum_card_fiberwise_eq_card_filter _ _ Prod.fst
    rw [he] at h
    exact h.trans (Nat.mul_le_mul_left _ (card_filter_le _ _))
  have hAB : A.card <= B.card + R.card := by
    apply le_trans (card_le_card (t := max B R) ?_) (card_union_le B R)
    intro i hi
    by_cases h : Membership.mem R i
    . exact mem_union_right _ h
    . exact mem_union_left _ (mem_sdiff.mpr (And.intro hi h))
  have hprod := Nat.mul_le_mul_right n hAB
  by_contra! hlarge
  have hu : 0 < A.card := by omega
  have hb := Nat.mul_le_mul_left l hSum
  have hc := Nat.mul_le_mul_right n (show l * R.card <= A.card from hlarge.le)
  have hd := Nat.mul_lt_mul_of_pos_right hvis hu
  have he := Nat.mul_le_mul_left l hprod
  nlinarith only [hb, hc, hd, he]

/-- A pair with too few visible differences has few affected rows and columns. -/
theorem visible_confinement (hn : 0 < n) (hH : H.IsHadamard) (hY : Y.IsHadamard)
    {M : Mask n} {A : Finset (Fin n)} {l : Nat} (hM : M <= A.product A)
    (hvis : l * visibleDistance M H Y + n < l * n) :
    exists R C : Finset (Fin n), R.card <= l * A.card /\ C.card <= l * A.card /\
      cells (delta H Y) <= R.product C := by
  let T := cells (delta H Y)
  let R := T.image Prod.fst
  let C := (cells (delta H.transpose Y.transpose)).image Prod.fst
  let M' := M.image Prod.swap
  have hM' : M' <= A.product A := by
    intro p hp
    cases mem_image.mp hp
    rename_i q hq
    have he := hq.2
    subst p
    have h := mem_product.mp (hM hq.1)
    exact mem_product.mpr (And.intro h.2 h.1)
  have hv : visibleDistance M' H.transpose Y.transpose = visibleDistance M H Y := by
    unfold visibleDistance M'
    rw [delta_transpose, cells_transpose, <- image_sdiff _ _ Prod.swap_injective,
      card_image_of_injective _ Prod.swap_injective]
  refine Exists.intro R (Exists.intro C (And.intro (row_confinement hn hH hY hM hvis) ?_))
  refine And.intro (row_confinement hn hH.transpose hY.transpose hM' (by rwa [hv])) ?_
  intro p hp
  refine mem_product.mpr (And.intro (mem_image_of_mem _ hp) ?_)
  apply mem_image_of_mem (f := Prod.fst) (a := p.swap)
  rw [delta_transpose, cells_transpose]
  exact mem_image_of_mem _ hp

end

end Masks
