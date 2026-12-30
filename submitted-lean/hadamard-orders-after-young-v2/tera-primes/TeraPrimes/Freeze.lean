import TeraPrimes.Partition

/-! Freezing on progressions and the loss in the correlation, T (7.12). -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def Factored (S : NilData) (k s : Nat) (I : Finset Int) (R : Real) (F : Weight) :=
  exists U, U <= R /\ S.fact k s I U F

def LocalTests (S : NilData) (k s : Nat) (I : Finset Int) (B : Real) (F : Weight) :=
  exists t : Nat, 0 < t /\ (t : Real) <= B /\ forall m, m IN I ->
    exists j, j < s /\ exists G, Test S k j B G /\ forall n, n IN I ->
      n.toNat % t = m.toNat % t ->
      Norm.norm (F n - G n) * I.card <= B ^ 2 * |(n : Real) - m|

/-- T pp. 47 to 49, in particular (7.13), using Leng, arXiv:2312.10772v5,
Lemmas B.3, B.4, B.6, B.9, B.12, B.13(iii) and B.15. -/
def FrozenTests (S : NilData) (k : Nat) :=
  Efficient fun _ R B => forall (s : Nat) (I : Finset Int) (F : Weight),
    1 <= s -> s < k -> (exists y z, I = interval y z) ->
    Factored S k s I R F -> LocalTests S k s I B F

theorem corr_error (P : Finset Int) (f F G : Weight) {B : Real} (hb : 0 < B)
    (hf : bounded P f B) (hg : forall n, n IN P -> Norm.norm (F n - G n) <= 1 / B ^ 3) :
    Norm.norm (corr P f F) <= Norm.norm (corr P f G) + (P.card : Real) / B ^ 2 := by
  have h : Norm.norm (corr P f F - corr P f G) <= (P.card : Real) / B ^ 2 := by
    unfold corr
    rw [<- sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ <= P.sum (fun _ => (1 : Real) / B ^ 2) := by
        refine sum_le_sum fun n hn => ?_
        rw [<- mul_sub, _root_.norm_mul]
        refine (mul_le_mul (hf n hn) (hg n hn) (norm_nonneg _) hb.le).trans ?_
        field_simp
        exact le_rfl
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one_div]
  linarith [norm_sub_norm_le (corr P f F) (corr P f G)]

theorem freeze {S : NilData} {s k : Nat} {I P : Finset Int} {X B : Real}
    {F : Weight} {r : Nat} (hi : exists y z, I = interval y z) (hp : Progression I P r)
    (hb : 3 <= B) (hf : bounded I (errorWeight X) B)
    (hc : Big I P (errorWeight X) F B) (hg : LocalTests S k s I B F) :
    exists j, j < s /\ Detect S k j I X (B ^ 10) := by
  cases hi with | intro y h =>
  cases h with | intro z eq =>
  subst I
  let I := interval y z
  have hin : P SUB I := fun {_} hn => hp.subset _ hn
  have hI : 0 < (I.card : Real) := by
    exact_mod_cast (card_pos.mpr hp.2.1).trans_le (card_le_card hin)
  cases hg with | intro t ht =>
  let L := (I.card : Real) / B ^ 5
  have bp : 0 < B := by linarith
  have hL : 0 < L := by unfold L; positivity
  let l (n : Int) := (cell y L n, n.toNat % t)
  let D := (range (Nat.floor (B ^ 5) + 1)).product (range t)
  have hl (n : Int) (hn : n IN P) : l n IN D :=
    mem_product.mpr (And.intro (mem_range.mpr
      (Nat.lt_succ_of_le (cell_bound bp n (hin hn)))) (mem_range.mpr (Nat.mod_lt _ ht.1)))
  cases big_piece P I l D hl hin (errorWeight X) F hb (pieces_card hb ht.2.1) hI hc with
  | intro a ha =>
  let T := piece P l a
  have htP : T SUB P := filter_subset _ _
  have htI : T SUB I := fun {_} hn => hin (htP hn)
  have prog := piece_progression hp ht.1 (cell y L) (cell_mono _ hL) a ha.1
  cases ha.1 with | intro m hm =>
  cases ht.2.2 m (htI hm) with | intro j hj =>
  cases hj.2 with | intro G hG =>
  have hnear (n : Int) (hn : n IN T) : Norm.norm (F n - G n) <= 1 / B ^ 3 := by
    have eq : l n = l m := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    have h1 := hG.2 n (htI hn) (congrArg Prod.snd eq)
    have h2 := cell_close hL (mem_Ioc.mp (htI hn)).1 (mem_Ioc.mp (htI hm)).1
      (show cell y L n = cell y L m from congrArg Prod.fst eq)
    have h3 : Norm.norm (F n - G n) * (I.card : Real) <= B ^ 2 * ((I.card : Real) / B ^ 5) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg B))
    field_simp at h3
    field_simp
    exact h3
  have he := corr_error T (errorWeight X) F G bp (fun n hn => hf n (htI hn)) hnear
  have hlow : (I.card : Real) / B ^ 10 <= Norm.norm (corr T (errorWeight X) G) :=
    le_of_lt (lt_of_add_lt_add_right (ha.2.trans_le he))
  have hu : B <= B ^ 10 := by
    have h1 : 1 <= B := by linarith
    calc
      _ = B ^ 1 := by simp
      _ <= _ := by gcongr; norm_num
  refine Exists.intro j (And.intro hj.1 (Exists.intro T (Exists.intro _ (And.intro prog
    (Exists.intro G (And.intro (hG.1.mono hu) ?_))))))
  change (I.card : Real) <= B ^ 10 * Norm.norm (corr T (errorWeight X) G)
  field_simp at hlow
  linarith

end TeraPrimes
