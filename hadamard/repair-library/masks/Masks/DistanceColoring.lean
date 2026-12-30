import Masks.DistanceCount

/-! A finite count of colourings of the prescribed square. -/

namespace Masks

open Finset
open scoped Classical

noncomputable section

variable {n l s d : Nat}

private abbrev Coloring (S : Mask n) (L : Nat) := S -> Fin L

private def colorClass {S : Mask n} {L : Nat} (f : Coloring S L) (a : Fin L) : Mask n :=
  (univ.filter fun p : S => f p = a).image Subtype.val

private theorem mem_colorClass {S : Mask n} {L : Nat} {f : Coloring S L} {a : Fin L}
    {p : Cell n} : Membership.mem (colorClass f a) p <->
      exists hp : Membership.mem S p, f (Subtype.mk p hp) = a := by
  constructor
  . intro hp
    cases mem_image.mp hp
    rename_i q hq
    have h := hq.2
    subst p
    exact Exists.intro q.property (mem_filter.mp hq.1).2
  . intro h
    cases h
    rename_i hp ha
    exact mem_image.mpr (Exists.intro (Subtype.mk p hp)
      (And.intro (mem_filter.mpr (And.intro (mem_univ _) ha)) rfl))

private theorem exists_large_colorClass {S : Mask n} {L : Nat} (hL : 0 < L)
    (f : Coloring S L) : exists a, S.card <= L * (colorClass f a).card := by
  have hn : (univ : Finset (Fin L)).Nonempty := Exists.intro (Fin.mk 0 hL) (mem_univ _)
  cases exists_max_image (univ : Finset (Fin L)) (fun a => (colorClass f a).card) hn
  rename_i a ha
  refine Exists.intro a ?_
  have hs : (univ : Finset (Fin L)).sum (fun b => (colorClass f b).card) = S.card := by
    simpa [colorClass, card_image_of_injective _ Subtype.val_injective] using
      sum_card_fiberwise_eq_card_filter (univ : Finset S) (univ : Finset (Fin L)) f
  rw [<- hs]
  calc
    _ <= (univ : Finset (Fin L)).sum (fun _ => (colorClass f a).card) :=
      sum_le_sum ha.2
    _ = _ := by simp

private def coloringsWith (S U : Mask n) {L : Nat} (a : Fin L) :
    Finset (Coloring S L) :=
  univ.filter fun f => U <= colorClass f a

private theorem card_coloringsWith_le {S U : Mask n} {L : Nat} {a : Fin L} (hU : U <= S) :
    (coloringsWith S U a).card <= L ^ (S.card - U.card) := by
  let remaining : Mask n := S \ U
  let restrict (f : coloringsWith S U a) : remaining -> Fin L := fun p =>
    f.val (Subtype.mk p.val (mem_sdiff.mp p.property).1)
  have hi : Function.Injective restrict := by
    intro f g h
    apply Subtype.ext
    funext p
    by_cases hp : Membership.mem U p.val
    . have hf := mem_colorClass.mp ((mem_filter.mp f.property).2 hp)
      have hg := mem_colorClass.mp ((mem_filter.mp g.property).2 hp)
      exact hf.choose_spec.trans hg.choose_spec.symm
    . exact congrFun h (Subtype.mk p.val (mem_sdiff.mpr (And.intro p.property hp)))
  have hc := Fintype.card_le_of_injective restrict hi
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, remaining, card_sdiff_of_subset hU]
    using hc

private theorem scaled_card_biUnion_le {alpha beta : Type*} [DecidableEq beta] (I : Finset alpha)
    (F : alpha -> Finset beta) {k b : Nat} (h : forall i, Membership.mem I i -> k * (F i).card <= b) :
    k * (I.biUnion F).card <= I.card * b := by
  refine (Nat.mul_le_mul_left k card_biUnion_le).trans ?_
  rw [mul_sum]
  simpa using (sum_le_sum (s := I) h)

private abbrev colors (l : Nat) : Nat := 2 ^ (3 * l)

private def witnesses (S T : Mask n) (l : Nat) : Finset (Mask n) :=
  T.powerset.filter fun U => U <= S /\ T.card <= l * U.card

private def badFor (S T : Mask n) {l : Nat} (a : Fin (colors l)) :
    Finset (Coloring S (colors l)) :=
  (witnesses S T l).biUnion fun U => coloringsWith S U a

private def badForWeight (S : Mask n) (s d : Nat) {l : Nat} (a : Fin (colors l)) :
    Finset (Coloring S (colors l)) :=
  (smallSupports n s d).biUnion fun T => badFor S T a

private def badColorings (S : Mask n) (s l : Nat) : Finset (Coloring S (colors l)) :=
  (Icc n (n ^ 2)).biUnion fun d => univ.biUnion fun a : Fin (colors l) =>
    badForWeight S s d a

/-- Fixing the colour on U leaves only the choices on its complement.
The factor on the left pays for the two counts at weight d and still
saves a factor 2^n. -/
private theorem scaled_coloringsWith_le {S U : Mask n} {a : Fin (colors l)}
    (hn : n <= d) (hU : U <= S) (hd : d <= l * U.card) :
    2 ^ (2 * d + n) * (coloringsWith S U a).card <= colors l ^ S.card := by
  have hexp : 2 * d + n <= 3 * l * U.card := by
    rw [Nat.mul_assoc]
    have h := Nat.mul_le_mul_left 3 hd
    omega
  have hpow : 2 ^ (2 * d + n) <= colors l ^ U.card := by
    change _ <= (2 ^ (3 * l)) ^ U.card
    rw [<- pow_mul]
    exact Nat.pow_le_pow_right (by decide) hexp
  calc
    _ <= colors l ^ U.card * colors l ^ (S.card - U.card) :=
      Nat.mul_le_mul hpow (card_coloringsWith_le hU)
    _ = _ := by rw [<- pow_add, Nat.add_sub_of_le (card_le_card hU)]

private theorem scaled_badForWeight_le {S : Mask n} {a : Fin (colors l)}
    (hn : 2 <= n) (hd : n <= d) (hsl : 64 * (s : Real) * Real.log n <= n) :
    2 ^ n * (badForWeight S s d a).card <= colors l ^ S.card := by
  have hFor (T : Mask n) (hT : Membership.mem (smallSupports n s d) T) :
      2 ^ (2 * d + n) * (badFor S T a).card <= 2 ^ d * colors l ^ S.card := by
    have h := scaled_card_biUnion_le (witnesses S T l) (fun U => coloringsWith S U a)
      (fun U hu => by
        have hh := (mem_filter.mp hu).2
        exact scaled_coloringsWith_le hd hh.1 (by rw [<- card_of_mem_smallSupports hT]; exact hh.2))
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    exact (card_filter_le _ _).trans_eq (by rw [card_powerset, card_of_mem_smallSupports hT])
  have h := scaled_card_biUnion_le (smallSupports n s d) (fun T => badFor S T a) hFor
  have hc := h.trans (Nat.mul_le_mul_right _ (smallSupports_le_pow hn hd hsl))
  rw [<- mul_assoc, <- pow_add, <- two_mul, pow_add, mul_assoc] at hc
  exact Nat.le_of_mul_le_mul_left hc (by positivity)

private theorem few_badColorings {S : Mask n} (hn : 2 <= n)
    (hsl : 64 * (s : Real) * Real.log n <= n) (hsize : n ^ 2 * colors l < 2 ^ n) :
    (badColorings S s l).card < (univ : Finset (Coloring S (colors l))).card := by
  have h : 2 ^ n * (badColorings S s l).card <= n ^ 2 * (colors l * colors l ^ S.card) := by
    have houter := scaled_card_biUnion_le (Icc n (n ^ 2))
      (fun d => univ.biUnion fun a : Fin (colors l) => badForWeight S s d a)
      (fun d hd => by
        simpa using scaled_card_biUnion_le (univ : Finset (Fin (colors l)))
          (fun a => badForWeight S s d a)
          (fun a _ => scaled_badForWeight_le (S := S) (a := a) hn (mem_Icc.mp hd).1 hsl))
    exact houter.trans (Nat.mul_le_mul_right _ (by simp [Nat.card_Icc]; omega))
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hpow : 0 < colors l ^ S.card := by unfold colors; positivity
  have hlt : 2 ^ n * (badColorings S s l).card < 2 ^ n * colors l ^ S.card := by
    exact h.trans_lt (by simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right hsize hpow)
  by_contra! hlarge
  exact (not_le.mpr hlt) (Nat.mul_le_mul_left _ hlarge)

private theorem safe_colorClass {A : Finset (Fin n)} {f : Coloring (A.product A) (colors l)}
    {a : Fin (colors l)} (hn : 0 < n) (hl : 0 < l) (hs : l * A.card <= n)
    (hf : Not (Membership.mem (badColorings (A.product A) (l * A.card) l) f))
    {H Y : Mat n} (hH : H.IsHadamard) (hY : Y.IsHadamard) (hne : Ne H Y) :
    l * n <= l * visibleDistance (colorClass f a) H Y + n := by
  by_contra! hvis
  let M := colorClass f a
  let T := cells (delta H Y)
  let U := min T M
  let d := T.card
  have hM : M <= A.product A := fun _ hp => (mem_colorClass.mp hp).choose
  have hd : n <= d := distance_card_ge_order hn hH hY hne
  have hmax : d <= n ^ 2 := by simpa [d, T, Cell, sq] using T.card_le_univ
  cases visible_confinement hn hH hY hM hvis
  rename_i R hR
  cases hR
  rename_i C hRC
  have hT : Membership.mem (smallSupports n (l * A.card) d) T :=
    mem_smallSupports hH hY hs hRC.1 hRC.2.1 hRC.2.2
  have hlarge : d <= l * U.card := by
    have hsplit : visibleDistance M H Y + U.card = d := card_sdiff_add_card_inter T M
    have hm := congrArg (fun k => l * k) hsplit
    rw [Nat.mul_add] at hm
    have hstep := Nat.mul_le_mul_right (d - n) (show 1 <= l by omega)
    rw [one_mul, Nat.mul_sub_left_distrib] at hstep
    have hh : l * n <= l * d := Nat.mul_le_mul_left l hd
    change l * visibleDistance M H Y + n < l * n at hvis
    omega
  apply hf
  apply mem_biUnion.mpr
  refine Exists.intro d (And.intro (mem_Icc.mpr (And.intro hd hmax))
    (mem_biUnion.mpr (Exists.intro a (And.intro (mem_univ _) ?_))))
  apply mem_biUnion.mpr
  refine Exists.intro T (And.intro hT (mem_biUnion.mpr (Exists.intro U (And.intro ?_ ?_))))
  . exact mem_filter.mpr (And.intro (mem_powerset.mpr inter_subset_left)
      (And.intro ((inter_subset_right : U <= M).trans hM) hlarge))
  . exact mem_filter.mpr (And.intro (mem_univ _) inter_subset_right)

/-- A largest class of a colouring avoiding every monochromatic witness. -/
theorem exists_finite_visible_mask {r l n : Nat} (hn : 2 <= n) (hl : 0 < l)
    (hr : r <= n) (hs : l * r <= n)
    (hsl : 64 * ((l * r : Nat) : Real) * Real.log n <= n)
    (hsize : n ^ 2 * 2 ^ (3 * l) < 2 ^ n) :
    exists M : Mask n, r ^ 2 <= 2 ^ (3 * l) * M.card /\
      forall H Y : Mat n, H.IsHadamard -> Y.IsHadamard -> Ne H Y ->
        l * n <= l * visibleDistance M H Y + n := by
  cases exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hr)
  rename_i A hA
  have hfew := few_badColorings (S := A.product A) (s := l * A.card)
    hn (by rwa [hA.2]) hsize
  have hnot : Not ((univ : Finset (Coloring (A.product A) (colors l))) <=
      badColorings (A.product A) (l * A.card) l) := fun h => (not_le.mpr hfew) (card_le_card h)
  cases not_subset.mp hnot
  rename_i f hf
  cases exists_large_colorClass (show 0 < colors l by unfold colors; positivity) f
  rename_i a ha
  refine Exists.intro (colorClass f a) (And.intro ?_
    (fun H Y => safe_colorClass (by omega) hl (by rwa [hA.2]) hf.2))
  have hc : (A.product A).card = r ^ 2 := (card_product A A).trans (by rw [hA.2, sq])
  rwa [hc] at ha

end

end Masks
