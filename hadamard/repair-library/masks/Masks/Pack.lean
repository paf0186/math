import Masks.PackFinite
import Masks.PackScales
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

namespace Masks

open Finset Function
open scoped BigOperators

noncomputable section

variable {n : Nat}

private theorem maskScale_pos (hn : 1 < n) : 0 < maskScale n := by
  have hn' : (1 : Real) < n := by exact_mod_cast hn
  exact div_pos (by positivity) (Real.log_pos hn')

private theorem bandCoefficient_nonneg {R : Nat} (hx : 1 <= bandScale n R) :
    0 <= bandCoefficient n R := by
  have hlog := Real.log_nonneg (show 1 <= 4 * bandScale n R by linarith)
  exact div_nonneg (mul_nonneg (by norm_num) hlog) (by linarith)

private theorem powTwo_pos {a : Nat} (h : PowTwo a) : 0 < a := by
  unfold PowTwo at h
  choose k hk using h
  rw [hk]
  positivity

private theorem packed_mono {E M : Mask n} (hEM : E <= M) (h : Packed E) : Packed M := by
  unfold Packed at h
  choose l a b hsize using h
  choose f g hblocks using hsize.2.2.2.2
  refine Exists.intro l (Exists.intro a (Exists.intro b ?_))
  refine And.intro hsize.1 (And.intro hsize.2.1 (And.intro hsize.2.2.1 (And.intro hsize.2.2.2.1 ?_)))
  exact Exists.intro f (Exists.intro g (And.intro hblocks.1
    (And.intro hblocks.2.1 (fun i x y => hEM (hblocks.2.2 i x y)))))

def transposeMask (E : Mask n) : Mask n :=
  E.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

@[simp] theorem mem_transposeMask {E : Mask n} {i j : Fin n} :
    Membership.mem (transposeMask E) (i, j) <-> Membership.mem E (j, i) := by
  simp [transposeMask]

@[simp] theorem card_transposeMask (E : Mask n) : (transposeMask E).card = E.card := card_map _

private theorem transposeMask_mono {E M : Mask n} (h : E <= M) :
    transposeMask E <= transposeMask M := by
  intro p hp
  exact mem_transposeMask.mpr (h (mem_transposeMask.mp hp))

private theorem packed_of_transpose {E : Mask n} (h : Packed (transposeMask E)) : Packed E := by
  unfold Packed at h
  choose l a b hsize using h
  choose f g hblocks using hsize.2.2.2.2
  refine Exists.intro l (Exists.intro b (Exists.intro a ?_))
  refine And.intro hsize.1 (And.intro hsize.2.2.1 (And.intro hsize.2.1 (And.intro ?_ ?_)))
  . simpa [mul_right_comm] using hsize.2.2.2.1
  . exact Exists.intro g (Exists.intro f (And.intro hblocks.2.1
      (And.intro hblocks.1 (fun i y x => mem_transposeMask.mp (hblocks.2.2 i x y)))))

private theorem colEdges_card_le (E : Mask n) (j : Fin n) : (colEdges E j).card <= n := by
  refine (show (colEdges E j).card <= (univ : Finset (Fin n)).card from ?_).trans (by simp)
  refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
  intro p hp q hq hi
  have hleft : p.2 = j := (mem_filter.mp hp).2
  have hright : q.2 = j := (mem_filter.mp hq).2
  exact Prod.ext hi (hleft.trans hright.symm)

/-- One band with controlled row degrees. The cap can be the floor of twice the
total edge count divided by the padded side length. -/
theorem band_card_le (hchoose : BandChoiceAt n) (hn : 1 < n)
    {R dr e : Nat} {E : Mask n} {S T : Finset (Fin n)}
    (hx : 1 <= bandScale n R) (hR : R <= 2 * n)
    (hE : E <= S.product T) (hS : S.card <= R) (hT : T.card <= R)
    (hr : forall i, (rowEdges E i).card <= dr) (hdr : (R : Real) * dr <= 2 * e)
    (hnot : Not (Packed E)) :
    (E.card : Real) <= (e : Real) * bandCoefficient n R + bandRemainder n R := by
  let x := bandScale n R
  let t := maskScale n
  let p : Real := E.card / (R : Real) ^ 2
  have ht : 0 < t := maskScale_pos hn
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hxR : x * t = R := by
    change (R : Real) / t * t = R
    field_simp [ht.ne']
  have hRpos : (0 : Real) < R := by rw [<- hxR]; positivity
  have hpm : p * (R : Real) ^ 2 = E.card := by dsimp [p]; field_simp [hRpos.ne']
  have hp1 : p <= 1 := by
    have hcard := (card_le_card hE).trans
      (show (S.product T).card <= R * R by simpa only [Finset.product_eq_sprod, card_product] using Nat.mul_le_mul hS hT)
    unfold p
    field_simp [hRpos]
    rw [pow_two]
    exact_mod_cast hcard
  have hcoef : 0 <= (e : Real) * bandCoefficient n R :=
    mul_nonneg (Nat.cast_nonneg _) (bandCoefficient_nonneg hx)
  by_cases hp : (1 / x) ^ 3 <= p
  . have hex := hchoose R p hx hR hp hp1
    choose l a b hc using hex
    have hl := hc.1
    have ha := hc.2.1
    have hb := hc.2.2.1
    have heq := hc.2.2.2.1
    have hroom := hc.2.2.2.2.1
    have hsize := hc.2.2.2.2.2.1
    have hcoef' := hc.2.2.2.2.2.2.1
    have hcol := hc.2.2.2.2.2.2.2
    have ha0 : (0 : Real) < a := by exact_mod_cast powTwo_pos ha
    have hb0 : (0 : Real) < b := by exact_mod_cast powTwo_pos hb
    have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
    let cost : Real := ((l * (a * dr + b * n) : Nat) : Real)
    have hcost : (E.card : Real) < 2 * cost := by
      by_contra! h
      have hbudget : p / 2 * (R : Real) ^ 2 + cost <= E.card := by linarith only [h, hpm]
      have hex := pack_blocks_of_density E S T hE hS hT
        (by exact_mod_cast hRpos) (powTwo_pos ha) (powTwo_pos hb)
        (show 0 < p / 2 by positivity) (by convert hroom using 1; ring)
        (by rw [show p / 2 / 2 = p / 4 by ring]; exact hsize) hr (colEdges_card_le E) hbudget
      choose f g hblocks using hex
      apply hnot
      refine Exists.intro l (Exists.intro a (Exists.intro b ?_))
      refine And.intro hl (And.intro ha (And.intro hb (And.intro heq ?_)))
      exact Exists.intro f (Exists.intro g (And.intro f.injective (And.intro g.injective hblocks)))
    have hprod : (l : Real) * a * b = n := by exact_mod_cast heq
    have hd : (dr : Real) <= 2 * e / R := by field_simp [hRpos]; simpa [mul_comm] using hdr
    have hrow : 2 * (l : Real) * a * dr <= (e : Real) * bandCoefficient n R := calc
      _ <= 2 * (l : Real) * a * (2 * e / R) := by gcongr
      _ = (e : Real) * (4 * (n : Real) / (b * R)) := by
        rw [<- hprod]
        field_simp
        ring
      _ <= _ := by gcongr
    have hcol' : 2 * (l : Real) * b * n <= 4 * (n : Real) ^ (7 / 4 : Real) := calc
      _ = 2 * (n : Real) ^ 2 / a := by
        rw [<- hprod]
        field_simp
      _ <= _ := hcol
    have hsplit : 2 * cost = 2 * (l : Real) * a * dr + 2 * (l : Real) * b * n := by
      dsimp [cost]
      push_cast
      ring
    have hrem : 0 <= t ^ 2 / x := by positivity
    unfold bandRemainder
    change _ <= _ + (t ^ 2 / x + _)
    linarith only [hcost, hsplit, hrow, hcol', hrem]
  . have hscale : (1 / x) ^ 3 * (R : Real) ^ 2 = t ^ 2 / x := by
      rw [<- hxR]
      field_simp
    have hsmall : (E.card : Real) <= t ^ 2 / x := calc
      _ = p * (R : Real) ^ 2 := hpm.symm
      _ <= (1 / x) ^ 3 * (R : Real) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hp)) (by positivity)
      _ = _ := hscale
    have hrem : 0 <= 4 * (n : Real) ^ (7 / 4 : Real) := by positivity
    unfold bandRemainder
    change _ <= _ + (t ^ 2 / x + _)
    linarith only [hsmall, hcoef, hrem]

/-- One-based rank in decreasing row degree. Ties follow the original indices. -/
def rowRank (M : Mask n) (i : Fin n) : Nat :=
  ((Tuple.sortDesc (fun i => (rowEdges M i).card)).symm i).val + 1

theorem rowRank_le (M : Mask n) (i : Fin n) : rowRank M i <= n := by
  unfold rowRank
  exact Nat.succ_le_of_lt (Fin.isLt _)

theorem rowRank_mul_degree_le (M : Mask n) (i : Fin n) :
    rowRank M i * (rowEdges M i).card <= M.card := by
  let d (i : Fin n) := (rowEdges M i).card
  let s := Tuple.sortDesc d
  let k := s.symm i
  have hsort : Antitone (Function.comp d s) := Tuple.antitone_sortDesc d
  change (k.val + 1) * d i <= M.card
  calc
    _ = (Iic k).sum (fun _ => d i) := by simp
    _ <= (Iic k).sum (fun j => d (s j)) := by
      refine sum_le_sum fun j hj => ?_
      simpa [k] using hsort (mem_Iic.mp hj)
    _ <= univ.sum (fun j => d (s j)) := sum_le_sum_of_subset (subset_univ _)
    _ = univ.sum d := Equiv.sum_comp s d
    _ = _ := sum_rowEdges M univ (fun _ _ => mem_univ _)

private def rowsOfRank (M : Mask n) (R : Nat) : Finset (Fin n) :=
  univ.filter fun i => rowRank M i <= R

private theorem card_rowsOfRank (M : Mask n) (R : Nat) : (rowsOfRank M R).card <= R := by
  let s := Tuple.sortDesc (fun i => (rowEdges M i).card)
  let f (i : rowsOfRank M R) : Fin R :=
    Fin.mk (s.symm i.val).val (Nat.lt_of_succ_le (mem_filter.mp i.property).2)
  have hf : Injective f := fun i j h =>
    Subtype.ext (s.symm.injective (Fin.ext (congrArg (fun x : Fin R => x.val) h)))
  simpa using Fintype.card_le_of_injective f hf

private theorem rowEdges_card_le_div {E M : Mask n} (hEM : E <= M) {r : Nat}
    (hr : 0 < r) (hrank : forall p, Membership.mem E p -> r < rowRank M p.1) (i : Fin n) :
    (rowEdges E i).card <= M.card / r := by
  by_cases hi : r < rowRank M i
  . apply (Nat.le_div_iff_mul_le hr).2
    have hmon : (rowEdges E i).card <= (rowEdges M i).card :=
      card_le_card (filter_subset_filter _ hEM)
    calc
      _ <= (rowEdges M i).card * rowRank M i := Nat.mul_le_mul hmon hi.le
      _ <= _ := by rw [mul_comm]; exact rowRank_mul_degree_le M i
  . have hempty : rowEdges E i = (EmptyCollection.emptyCollection : Mask n) := by
      refine filter_eq_empty_iff.2 fun p hp he => ?_
      exact hi (by simpa only [he] using hrank p hp)
    simp [hempty]

/-- The part of the mask within rank `R` on both axes. -/
def rankSquare (M : Mask n) (R : Nat) : Mask n :=
  M.filter fun p => rowRank M p.1 <= R /\ rowRank (transposeMask M) p.2 <= R

/-- The shell where the larger endpoint rank is a row rank. Ties go to rows. -/
def rowBand (M : Mask n) (r : Nat) : Mask n :=
  (rankSquare M (2 * r)).filter fun p =>
    r < rowRank M p.1 /\ rowRank (transposeMask M) p.2 <= rowRank M p.1

/-- The shell where the larger endpoint rank is a column rank. -/
def colBand (M : Mask n) (r : Nat) : Mask n :=
  (rankSquare M (2 * r)).filter fun p =>
    r < rowRank (transposeMask M) p.2 /\ rowRank M p.1 < rowRank (transposeMask M) p.2

private theorem rankSquare_subset_product (M : Mask n) (R : Nat) :
    rankSquare M R <= (rowsOfRank M R).product (rowsOfRank (transposeMask M) R) := by
  intro p hp
  have h := (mem_filter.mp hp).2
  exact mem_product.mpr (And.intro (mem_filter.mpr (And.intro (mem_univ _) h.1))
    (mem_filter.mpr (And.intro (mem_univ _) h.2)))

theorem card_rankSquare_le (M : Mask n) (R : Nat) : (rankSquare M R).card <= R ^ 2 := by
  refine (card_le_card (rankSquare_subset_product M R)).trans ?_
  simpa only [Finset.product_eq_sprod, card_product, pow_two] using
    Nat.mul_le_mul (card_rowsOfRank M R) (card_rowsOfRank (transposeMask M) R)

theorem card_rankSquare_double_le (M : Mask n) (r : Nat) :
    (rankSquare M (2 * r)).card <= (rankSquare M r).card +
      ((rowBand M r).card + (colBand M r).card) := by
  have hcover : rankSquare M (2 * r) <= max (rankSquare M r) (max (rowBand M r) (colBand M r)) := by
    intro p hp
    by_cases hsmall : rowRank M p.1 <= r /\ rowRank (transposeMask M) p.2 <= r
    . exact mem_union_left _ (mem_filter.mpr (And.intro (mem_filter.mp hp).1 hsmall))
    . by_cases hrow : rowRank (transposeMask M) p.2 <= rowRank M p.1
      . exact mem_union_right _ (mem_union_left _ (mem_filter.mpr (And.intro hp (And.intro (by omega) hrow))))
      . exact mem_union_right _ (mem_union_right _ (mem_filter.mpr (And.intro hp (And.intro (by omega) (by omega)))))
  exact (card_le_card hcover).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add_left (card_union_le _ _) _

private theorem rowBand_card_le (hchoose : BandChoiceAt n) (hn : 1 < n)
    (M : Mask n) {r : Nat} (hr : 0 < r) (hx : 1 <= bandScale n (2 * r))
    (hR : 2 * r <= 2 * n) (hnot : Not (Packed M)) :
    ((rowBand M r).card : Real) <= M.card * bandCoefficient n (2 * r) + bandRemainder n (2 * r) := by
  have hsub : rowBand M r <= rankSquare M (2 * r) := filter_subset _ _
  have hm : rowBand M r <= M := hsub.trans (filter_subset _ _)
  have hdegree := rowEdges_card_le_div hm hr (fun _ hp => (mem_filter.mp hp).2.1)
  have hcap : ((2 * r : Nat) : Real) * (M.card / r : Nat) <= 2 * M.card := by
    exact_mod_cast (calc
      (2 * r) * (M.card / r) = 2 * (M.card / r * r) := by ring
      _ <= 2 * M.card := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  exact band_card_le hchoose hn hx hR (hsub.trans (rankSquare_subset_product M _))
    (card_rowsOfRank M _) (card_rowsOfRank (transposeMask M) _) hdegree hcap
    (fun h => hnot (packed_mono hm h))

private theorem colBand_card_le (hchoose : BandChoiceAt n) (hn : 1 < n)
    (M : Mask n) {r : Nat} (hr : 0 < r) (hx : 1 <= bandScale n (2 * r))
    (hR : 2 * r <= 2 * n) (hnot : Not (Packed M)) :
    ((colBand M r).card : Real) <= M.card * bandCoefficient n (2 * r) + bandRemainder n (2 * r) := by
  have hsub : colBand M r <= rankSquare M (2 * r) := filter_subset _ _
  have hm : colBand M r <= M := hsub.trans (filter_subset _ _)
  have hp : transposeMask (colBand M r) <=
      (rowsOfRank (transposeMask M) (2 * r)).product (rowsOfRank M (2 * r)) := by
    intro p hp
    exact mem_product.mpr (mem_product.mp
      (rankSquare_subset_product M _ (hsub (mem_transposeMask.mp hp)))).symm
  have hdegree := rowEdges_card_le_div (transposeMask_mono hm) hr
    (fun _ hp => (mem_filter.mp (mem_transposeMask.mp hp)).2.1)
  have hcap : ((2 * r : Nat) : Real) * ((transposeMask M).card / r : Nat) <= 2 * M.card := by
    rw [card_transposeMask]
    exact_mod_cast (calc
      (2 * r) * (M.card / r) = 2 * (M.card / r * r) := by ring
      _ <= 2 * M.card := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  have h := band_card_le hchoose hn hx hR hp
    (card_rowsOfRank (transposeMask M) _) (card_rowsOfRank M _) hdegree hcap
    (fun h => hnot (packed_mono hm (packed_of_transpose h)))
  simpa only [card_transposeMask] using h

private theorem bandRadius_succ (r j : Nat) : bandRadius r (j + 1) = 2 * bandRadius r j := by
  simp [bandRadius, pow_succ, mul_left_comm, mul_comm]

private theorem bandRadius_mono (r : Nat) : Monotone (bandRadius r) := by
  intro j k hj
  exact Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide) hj)

private theorem card_le_of_no_packing (hchoose : BandChoiceAt n) (hn : 1 < n)
    (M : Mask n) (hnot : Not (Packed M)) {r J : Nat} {B : Real}
    (hr : maskScale n <= r) (hcover : n <= bandRadius r J)
    (hpadding : bandRadius r J <= 2 * n)
    (hcoefficient : 2 * ((range J).sum (fun j => bandCoefficient n (bandRadius r (j + 1)))) <= 1 / 2)
    (hremainder : (r : Real) ^ 2 +
      2 * ((range J).sum (fun j => bandRemainder n (bandRadius r (j + 1)))) <= B * maskScale n ^ 2) :
    (M.card : Real) <= 2 * B * maskScale n ^ 2 := by
  have hpos : 0 < maskScale n := maskScale_pos hn
  have hrpos : 0 < r := by exact_mod_cast (hpos.trans_le hr)
  let charge (j : Nat) : Real :=
    M.card * bandCoefficient n (bandRadius r (j + 1)) + bandRemainder n (bandRadius r (j + 1))
  have hstep (j : Nat) (hj : j < J) :
      ((rankSquare M (bandRadius r (j + 1))).card : Real) <=
      (rankSquare M (bandRadius r j)).card + 2 * charge j := by
    let s := bandRadius r j
    have hs : r <= s := by simpa [bandRadius, s] using bandRadius_mono r (Nat.zero_le j)
    have hspos : 0 < s := hrpos.trans_le hs
    have h2s : 2 * s = bandRadius r (j + 1) := (bandRadius_succ r j).symm
    have hsR : 2 * s <= 2 * n := by rw [h2s]; exact (bandRadius_mono r hj).trans hpadding
    have hsx : 1 <= bandScale n (2 * s) := by
      unfold bandScale
      field_simp [hpos]
      exact hr.trans (by exact_mod_cast hs.trans (show s <= 2 * s by omega))
    have hrow := rowBand_card_le hchoose hn M hspos hsx hsR hnot
    have hcol := colBand_card_le hchoose hn M hspos hsx hsR hnot
    have hcard := card_rankSquare_double_le M s
    have hcard' : ((rankSquare M (2 * s)).card : Real) <= (rankSquare M s).card +
        ((rowBand M s).card + (colBand M s).card) := by exact_mod_cast hcard
    rw [h2s] at hrow hcol hcard'
    change _ <= _ + 2 * (_ + _)
    linarith only [hrow, hcol, hcard']
  have htel : forall j : Nat, j <= J -> ((rankSquare M (bandRadius r j)).card : Real) <=
      (r : Real) ^ 2 + 2 * (range j).sum charge := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa [bandRadius] using (show ((rankSquare M r).card : Real) <= (r : Real) ^ 2 by
        exact_mod_cast card_rankSquare_le M r)
    | succ j ih =>
      intro hj
      have h := hstep j hj
      have hprev := ih (Nat.le_of_succ_le hj)
      rw [sum_range_succ]
      linarith only [h, hprev]
  have hfull : rankSquare M (bandRadius r J) = M := by
    exact filter_true_of_mem (fun p _ =>
      And.intro ((rowRank_le M p.1).trans hcover) ((rowRank_le (transposeMask M) p.2).trans hcover))
  have hM := htel J le_rfl
  rw [hfull] at hM
  simp only [charge, sum_add_distrib, <- mul_sum] at hM
  have hcoef := mul_le_mul_of_nonneg_left hcoefficient (Nat.cast_nonneg M.card : (0 : Real) <= M.card)
  linarith only [hM, hcoef, hremainder]

/-- The upper bound for packing at powers of two. The two hypotheses contain
only numerical statements about block sizes and the sum of the band charges. -/
theorem packing (hchoices : BandChoices) (hsum : BandSummation) :
    exists (C : Real) (N : Nat), 0 < C /\ forall n : Nat, N <= n -> PowTwo n -> forall M : Mask n,
      C * (n : Real) ^ 2 / (Real.log n) ^ 2 < M.card -> Packed M := by
  unfold BandChoices at hchoices
  choose Nchoice hchoice using hchoices
  unfold BandSummation at hsum
  choose B hB using hsum
  have hBpos := hB.1
  choose Nsum hsumN using hB.2
  refine Exists.intro (2 * B) (Exists.intro (max Nchoice Nsum) (And.intro (by positivity) ?_))
  intro n hN hp M hlarge
  have hs := hsumN n ((le_max_right _ _).trans hN)
  choose r J hs' using hs.2
  by_contra hnot
  have h := card_le_of_no_packing (hchoice n ((le_max_left _ _).trans hN) hs.1 hp)
    hs.1 M hnot hs'.1 hs'.2.1 hs'.2.2.1 hs'.2.2.2.1 hs'.2.2.2.2
  rw [maskScale, div_pow, <- mul_div_assoc] at h
  exact (not_lt_of_ge h) hlarge

end
end Masks
