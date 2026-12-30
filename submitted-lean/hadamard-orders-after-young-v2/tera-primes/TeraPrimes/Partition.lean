import TeraPrimes.Nil

/-! Partition a progression simultaneously by a period and by short
real intervals. T Section 7, immediately before (7.12). -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def piece {A : Type} [DecidableEq A] (P : Finset Int) (l : Int -> A) (a : A) :=
  P.filter fun n => l n = a

theorem piece_progression {I P : Finset Int} {r t : Nat} (hp : Progression I P r)
    (ht : 0 < t) (b : Int -> Nat) (hb : Monotone b) (a : Prod Nat Nat)
    (hn : (piece P (fun n => (b n, n.toNat % t)) a).Nonempty) :
    Progression I (piece P (fun n => (b n, n.toNat % t)) a) (Nat.lcm r t) := by
  cases hp with | intro hr h =>
  cases h.2 with | intro y h =>
  cases h with | intro z h =>
  cases h with | intro u h =>
  have eq := h.2
  subst P
  let T := piece (slice y z r u) (fun n => (b n, n.toNat % t)) a
  let l := T.min' hn
  let m := T.max' hn
  have hl : l IN T := min'_mem _ _
  have hm : m IN T := max'_mem _ _
  have low := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hl).1).1
  have high := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).1).1
  have h1 := (mem_filter.mp hl).2
  have h2 := (mem_filter.mp hm).2
  change (b l, l.toNat % t) = a at h1
  change (b m, m.toNat % t) = a at h2
  have hr0 : Nat.ModEq r l.toNat u := (mem_filter.mp (mem_filter.mp hl).1).2
  have sub (n : Int) : n IN interval (l.toNat - 1) m.toNat <-> l <= n /\ n <= m := by
    rw [interval, mem_Ioc]
    omega
  refine And.intro (Nat.lcm_pos hr ht) (And.intro hn ?_)
  use l.toNat - 1, m.toNat, l.toNat
  constructor
  next =>
    intro n hn
    have := (sub n).mp hn
    exact h.1 n (mem_Ioc.mpr (by omega))
  ext n
  conv_rhs => rw [slice, mem_filter, sub]
  constructor
  next =>
    intro hd
    have hns : n IN T := hd
    refine And.intro (And.intro (min'_le T n hns) (le_max' T n hns)) ?_
    have hnr : Nat.ModEq r n.toNat u := (mem_filter.mp (mem_filter.mp hd).1).2
    have hnt : (b n, n.toNat % t) = a := (mem_filter.mp hd).2
    exact Nat.mod_lcm (hnr.trans hr0.symm) (congrArg Prod.snd (hnt.trans h1.symm))
  next =>
    intro hd
    have hm0 : Nat.ModEq (Nat.lcm r t) n.toNat l.toNat := hd.2
    have hs : Nat.ModEq t n.toNat l.toNat := hm0.of_dvd (Nat.dvd_lcm_right _ _)
    have hbl : b l = b m := congrArg Prod.fst (h1.trans h2.symm)
    have he : b n = b l := le_antisymm ((hb hd.1.2).trans_eq hbl.symm) (hb hd.1.1)
    refine mem_filter.mpr (And.intro (mem_filter.mpr (And.intro (mem_Ioc.mpr ?_)
      ((hm0.of_dvd (Nat.dvd_lcm_left _ _)).trans hr0))) ?_)
    next => omega
    exact (Prod.ext he (show n.toNat % t = l.toNat % t from hs)).trans h1

def cell (y : Nat) (L : Real) (n : Int) := Nat.floor (((n : Real) - y) / L)

theorem cell_mono (y : Nat) {L : Real} (hl : 0 < L) : Monotone (cell y L) := by
  intro m n h
  unfold cell
  gcongr

theorem cell_bound {y z : Nat} {B : Real} (hb : 0 < B)
    (n : Int) (hn : n IN interval y z) :
    cell y (((interval y z).card : Real) / B ^ 5) n <= Nat.floor (B ^ 5) := by
  apply Nat.floor_mono
  have h := mem_Ioc.mp hn
  have sz : 0 < ((interval y z).card : Real) := by
    exact_mod_cast card_pos.mpr (Exists.intro n hn)
  have hle : n - (y : Int) <= ((interval y z).card : Int) := by
    rw [interval, Int.card_Ioc]; omega
  have h' : (n : Real) - y <= (interval y z).card := by exact_mod_cast hle
  field_simp
  exact h'

theorem cell_close {y : Nat} {n m : Int} {L : Real} (hl : 0 < L)
    (hn : (y : Int) < n) (hm : (y : Int) < m) (he : cell y L n = cell y L m) :
    |(n : Real) - m| <= L := by
  have n0 : (y : Real) < n := by exact_mod_cast hn
  have m0 : (y : Real) < m := by exact_mod_cast hm
  have sub (i j : Real) (hi : (y : Real) < j)
      (h : Nat.floor ((i-y)/L) = Nat.floor ((j-y)/L)) : i - j <= L := by
    have a := Nat.lt_floor_add_one ((i-y)/L)
    rw [h] at a
    have b := Nat.floor_le (div_nonneg (sub_nonneg.mpr hi.le) hl.le)
    have : (i-y)/L < (j-y)/L + 1 := by linarith
    field_simp at this
    linarith
  rw [abs_le]
  exact And.intro (by linarith [sub _ _ n0 he.symm]) (sub _ _ m0 he)

theorem pieces_card {B : Real} (hb : 3 <= B) {t : Nat} (ht : (t : Real) <= B) :
    (((range (Nat.floor (B ^ 5) + 1)).product (range t)).card : Real) <= B ^ 7 := by
  have h1 : 1 <= B := by linarith
  have h2 : 1 <= B ^ 5 := by calc
    _ = B ^ 0 := by simp
    _ <= _ := by gcongr; norm_num
  erw [card_product, card_range, card_range]
  push_cast
  have hf := Nat.floor_le (by linarith : 0 <= B ^ 5)
  calc
    _ <= (B ^ 5 + 1) * B := by gcongr
    _ <= (B ^ 5 * B) * B := by gcongr; nlinarith
    _ = _ := by ring

theorem big_piece {A : Type} [DecidableEq A] (P I : Finset Int) (l : Int -> A)
    (D : Finset A) (hl : forall n, n IN P -> l n IN D)
    (hsub : P SUB I) (f F : Weight) {B : Real} (hb : 3 <= B)
    (hsize : (D.card : Real) <= B ^ 7) (hI : 0 < (I.card : Real))
    (hbig : Big I P f F B) :
    exists a, (piece P l a).Nonempty /\ (I.card : Real) / B ^ 10 +
      ((piece P l a).card : Real) / B ^ 2 < Norm.norm (corr (piece P l a) f F) := by
  have bp : 0 < B := by linarith
  by_contra! h
  have total : corr P f F = D.sum fun a => corr (piece P l a) f F :=
    (sum_fiberwise_of_maps_to hl _).symm
  have mass : (D.sum fun a => ((piece P l a).card : Real)) = (P.card : Real) := by
    simpa [piece] using sum_fiberwise_of_maps_to hl (fun _ => (1 : Real))
  have bounds (a : A) :
      Norm.norm (corr (piece P l a) f F) <= (I.card : Real) / B ^ 10 +
        ((piece P l a).card : Real) / B ^ 2 := by
    cases (piece P l a).eq_empty_or_nonempty with
    | inl he => rw [he, corr, sum_empty, norm_zero]; positivity
    | inr hn => exact h a hn
  have hnorm : Norm.norm (corr P f F) <= (I.card : Real) / B ^ 3 + I.card / B ^ 2 := by
    rw [total]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun a _ => bounds a)).trans ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, <- sum_div, mass]
    have hc : (P.card : Real) <= I.card := by exact_mod_cast card_le_card hsub
    refine add_le_add ?_ (by gcongr)
    calc
      _ <= B ^ 7 * (I.card / B ^ 10) := by gcongr
      _ = _ := by field_simp
  have ht := le_trans hbig (mul_le_mul_of_nonneg_left hnorm bp.le)
  field_simp at ht
  nlinarith

end TeraPrimes
