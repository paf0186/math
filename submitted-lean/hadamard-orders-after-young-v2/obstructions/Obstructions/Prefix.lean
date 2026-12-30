import Obstructions.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Farrell, 2612.09452v1, Theorem 7.1. -/

namespace Obstructions

open Finset
open scoped Classical

noncomputable section

variable {r : Nat}

/-- All positive aperiodic correlations of the prefix of length b vanish.
The empty prefix also satisfies this condition. -/
def ComplementaryPrefix (y : Nat -> Vec r) (b : Nat) : Prop :=
  forall d : Nat, 0 < d -> d < b ->
    (Ico d b).sum (fun t => univ.sum fun i => y t i * y (t - d) i) = 0

namespace Prefix

variable {y : Nat -> Vec r} {a b d j D N : Nat}

private def previous (y : Nat -> Vec r) (b : Nat) : Nat :=
  Nat.findGreatest (ComplementaryPrefix y) (b - 1)

private lemma previous_good (y : Nat -> Vec r) (b : Nat) :
    ComplementaryPrefix y (previous y b) := by
  have h0 : ComplementaryPrefix y 0 := fun d _ hd => (Nat.not_lt_zero d hd).elim
  exact Nat.findGreatest_spec (Nat.zero_le _) h0

private lemma previous_lt (y : Nat -> Vec r) (hb : 0 < b) : previous y b < b := by
  unfold previous
  exact lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)

private lemma le_previous (ha : ComplementaryPrefix y a) (hab : a < b) :
    a <= previous y b :=
  Nat.le_findGreatest (by omega) ha

private def term (y : Nat -> Vec r) (d t : Nat) : Real :=
  if d <= t then univ.sum fun i => y t i * y (t - d) i else 0

private lemma prefix_sum (hb : ComplementaryPrefix y b) (hd : 0 < d) :
    (range b).sum (term y d) = 0 := by
  have h : (range b).filter (fun t => d <= t) = Ico d b := by
    ext t
    simp [and_comm]
  unfold term
  rw [<- sum_filter, h]
  by_cases hdb : d < b
  . exact hb d hd hdb
  . rw [Ico_eq_empty_of_le (le_of_not_gt hdb), sum_empty]

private lemma gap_sum (ha : ComplementaryPrefix y a) (hb : ComplementaryPrefix y b)
    (hab : a <= b) (hd : 0 < d) :
    (Ico a b).sum (term y d) = 0 := by
  rw [sum_Ico_eq_sub _ hab, prefix_sum hb hd, prefix_sum ha hd, sub_self]

private lemma gap_energy (hy : forall t, t < N -> univ.sum (fun i => y t i ^ 2) = 1)
    (hb : b <= N) : (Ico a b).sum (term y 0) = ((b - a : Nat) : Real) := by
  have h : forall t, Membership.mem (Ico a b) t -> term y 0 t = 1 := by
    intro t ht
    simpa [term, pow_two] using hy t (lt_of_lt_of_le (mem_Ico.mp ht).2 hb)
  rw [sum_eq_card_nsmul h, Nat.card_Ico, nsmul_eq_mul, mul_one]

private abbrev Window (r D : Nat) := Prod (Fin (3 * D)) (Fin r) -> Real

/-- Store the reversed gap shifted by j as a linear functional on arrays.
Slot b + j - t corresponds to degree b - 1 + j - t in the paper.
For gaps shorter than 2D and j < D, every slot used is below 3D. -/
private def block (y : Nat -> Vec r) (D a b j : Nat) : Module.Dual Real (Window r D) :=
  (Ico a b).sum fun t =>
    if h : b + j - t < 3 * D then
      univ.sum fun i : Fin r =>
        HSMul.hSMul (y t i)
          (LinearMap.proj (Fin.mk (b + j - t) h, i) : Module.Dual Real (Window r D))
    else 0

/-- Pairing against this array reads coefficient n of the product with the word. -/
private def test (y : Nat -> Vec r) (D n : Nat) : Window r D :=
  fun p => if p.1.val <= n then y (n - p.1.val) p.2 else 0

private lemma block_apply {n : Nat} (y : Nat -> Vec r)
    (hgap : b - a < 2 * D) (hj : j < D) (hn : n <= b + j) :
    block y D a b j (test y D n) = (Ico a b).sum (term y (b + j - n)) := by
  unfold block
  rw [LinearMap.sum_apply]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_Ico.mp ht
  have hk : b + j - t < 3 * D := by omega
  have hle : b + j - t <= n <-> b + j - n <= t := by omega
  have heq : n - (b + j - t) = t - (b + j - n) := by omega
  rw [dite_eq_left hk, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply, test, hle, heq, term]
  by_cases h : b + j - n <= t <;> simp [h]

/-- Evaluate a relation at the first index with nonzero coefficient. -/
private lemma independent {I V : Type} [Fintype I] [AddCommGroup V] [Module Real V]
    (f : I -> Module.Dual Real V) (v : Nat -> V) (p : I -> Nat)
    (hp : Function.Injective p) (hdiag : forall i, Ne (f i (v (p i))) 0)
    (hzero : forall i n, n < p i -> f i (v n) = 0) :
    LinearIndependent Real f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  by_contra hk
  let s := univ.filter (fun i => Ne (c i) 0)
  have hs : s.Nonempty := Exists.intro k (mem_filter.mpr (And.intro (mem_univ k) hk))
  cases s.exists_min_image p hs with
  | intro i hi =>
    have hci := (mem_filter.mp hi.1).2
    have he := LinearMap.congr_fun hc (v (p i))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at he
    rw [sum_eq_single_of_mem i (mem_univ i)] at he
    . exact mul_ne_zero hci (hdiag i) he
    . intro l _ hli
      by_cases hl : c l = 0
      . rw [hl, zero_mul]
      . have hle := hi.2 l (mem_filter.mpr (And.intro (mem_univ l) hl))
        rw [hzero l _ (lt_of_le_of_ne hle (fun heq => hli (hp heq.symm))), mul_zero]

/-- In one gap class all the initial coefficient indices b+j are distinct. -/
private lemma distinct_shifts (s : Finset Nat)
    (good : forall b, Membership.mem s b -> ComplementaryPrefix y b)
    (lower : forall b, Membership.mem s b -> D <= b - previous y b) :
    Function.Injective (fun x : Prod s (Fin D) => x.1.val + x.2.val) := by
  intro x z h
  change x.1.val + x.2.val = z.1.val + z.2.val at h
  have he : x.1.val = z.1.val := by
    rcases lt_trichotomy x.1.val z.1.val with hlt | heq | hgt
    . have := le_previous (good _ x.1.property) hlt
      have := lower _ z.1.property
      have := x.2.isLt
      omega
    . exact heq
    . have := le_previous (good _ z.1.property) hgt
      have := lower _ x.1.property
      have := z.2.isLt
      omega
  exact Prod.ext (Subtype.ext he) (Fin.ext (by omega))

/-- Each endpoint contributes D independent shifts in dimension 3Dr. -/
private lemma class_bound (hy : forall t, t < N -> univ.sum (fun i => y t i ^ 2) = 1)
    (s : Finset Nat) (hD : 0 < D)
    (bound : forall b, Membership.mem s b -> b <= N)
    (good : forall b, Membership.mem s b -> ComplementaryPrefix y b)
    (lower : forall b, Membership.mem s b -> D <= b - previous y b)
    (upper : forall b, Membership.mem s b -> b - previous y b < 2 * D) :
    s.card <= 3 * r := by
  let f := fun x : Prod s (Fin D) =>
    block y D (previous y x.1.val) x.1.val x.2.val
  have hli : LinearIndependent Real f := by
    apply independent f (test y D) _ (distinct_shifts s good lower)
    . intro x
      dsimp only [f]
      rw [block_apply y (upper _ x.1.property) x.2.isLt le_rfl, Nat.sub_self,
        gap_energy hy (bound _ x.1.property)]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hD.trans_le (lower _ x.1.property)))
    . intro x n hn
      have h := lower _ x.1.property
      dsimp only [f]
      rw [block_apply y (upper _ x.1.property) x.2.isLt hn.le]
      exact gap_sum (previous_good y _) (good _ x.1.property) (by omega)
        (Nat.sub_pos_of_lt hn)
  have hdim := hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Module.finrank_linearMap_self, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_right_comm 3 D r] at hdim
  exact Nat.le_of_mul_le_mul_right hdim hD

end Prefix

open Prefix

/-- Farrell, 2612.09452v1, Theorem 7.1. Count the nonempty complementary
prefixes of a word whose letters before N are unit vectors. -/
theorem prefix_bound (y : Nat -> (Fin r -> Real)) (N : Nat)
    (hy : forall t, t < N -> univ.sum (fun i => y t i ^ 2) = 1) :
    ((Icc 1 N).filter (ComplementaryPrefix y)).card <= 3 * r * (1 + Nat.log 2 N) := by
  let s := (Icc 1 N).filter (ComplementaryPrefix y)
  let level := fun b => Nat.log 2 (b - previous y b)
  have maps : forall b, Membership.mem s b ->
      Membership.mem (range (1 + Nat.log 2 N)) (level b) := by
    intro b hb
    have h := (mem_Icc.mp (mem_filter.mp hb).1).2
    apply mem_range.mpr
    have hlog : level b <= Nat.log 2 N :=
      Nat.log_mono_right (le_trans (Nat.sub_le _ _) h)
    omega
  suffices h : s.card <= 3 * r * (range (1 + Nat.log 2 N)).card by
    rwa [card_range] at h
  apply card_le_mul_card_image_of_maps_to maps
  intro k _
  apply class_bound hy _ (D := 2 ^ k) (by positivity)
  . intro b hb
    exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1).2
  . intro b hb
    exact (mem_filter.mp (mem_filter.mp hb).1).2
  . intro b hb
    have h := mem_filter.mp hb
    have hpos := (mem_Icc.mp (mem_filter.mp h.1).1).1
    rw [<- h.2]
    exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.sub_pos_of_lt (previous_lt y hpos)))
  . intro b hb
    rw [<- (mem_filter.mp hb).2, <- Nat.pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _

end
end Obstructions
