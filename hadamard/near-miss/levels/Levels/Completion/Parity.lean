module

public import Levels.Completion.Normal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A parity condition gives the addition test at all quarter-orders. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
variable {q n : Nat} {c d x y : Vec q} {w v r : Word q}

def Uniform (w : Word q) := Or (forall i, Dvd.dvd 2 (w i)) (forall i, w i % 2 = 1)

theorem Uniform.relative (h : Uniform w) (hr : Signs r) :
    Exists fun t : Int => forall i, Dvd.dvd 2 (w i - t * r i) := by
  rcases h with h|h
  . exact Exists.intro 0 (by simpa using h)
  refine Exists.intro 1 (fun i => ?_)
  have := h i
  rcases hr i with e|e <;> omega

theorem Uniform.dot (hw : Uniform w) (hv : Uniform v) (hr : Signs r)
    (ew : dotProduct r w = 0) (ev : dotProduct r v = 0) :
    Dvd.dvd 4 (dotProduct w v) := by
  cases hw.relative hr
  rename_i t ht
  cases hv.relative hr
  rename_i u hu
  have h : Dvd.dvd 4 (dotProduct (w - HSMul.hSMul t r) (v - HSMul.hSMul u r)) :=
    dvd_sum fun i _ => mul_dvd_mul (ht i) (hu i)
  have e : dotProduct r r = 4*(q:Int) := by
    rw [signs_dot hr, Fintype.card_sum,Fintype.card_fin]
    omega
  rw [sub_dotProduct,dotProduct_sub, dotProduct_sub, dotProduct_smul,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_comm w r,ew,ev,e] at h
  simp only [smul_eq_mul,mul_zero,sub_zero] at h
  cases h
  rename_i k hk
  refine Exists.intro (k-t*u*q) ?_
  linear_combination hk

theorem even_length (h : forall i, Dvd.dvd 2 (w i)) (hr : Signs r)
    (er : dotProduct r w = 0) : Dvd.dvd 8 (dotProduct w w) := by
  have each (i) : Dvd.dvd 8 (w i * w i - 2 * (r i * w i)) := by
    cases h i
    rename_i t ht
    have even : Dvd.dvd 2 (t*(t-r i)) := by
      have alt : Or (Dvd.dvd 2 t) (Dvd.dvd 2 (t-r i)) := by
        rcases hr i with h|h <;> omega
      exact alt.elim (fun e => dvd_mul_of_dvd_left e _) (fun e => dvd_mul_of_dvd_right e _)
    cases even
    rename_i k hk
    refine Exists.intro k ?_
    rw [ht]
    linear_combination 4*hk
  have e := dvd_sum (s := univ) fun i _ => each i
  rw [sum_sub_distrib, <- mul_sum] at e
  change Dvd.dvd 8 (dotProduct w w - 2 * dotProduct r w) at e
  simpa [er] using e

namespace Pair
variable (p : Pair q)

def Refined (c : Vec q) := Exists fun d => And (p.Rel c d) (Uniform (join c d))

def RefinedMany := Exists fun C : Sq q =>
  And (forall i, And (p.Refined (C i)) (dotProduct (C i) (C i) = a q))
      (forall i j, Ne i j -> And (Ne (C i) (C j)) (Ne (C i) (-C j)))

theorem refined_integral (h : p.Refined c) (g : p.Refined x) :
    Dvd.dvd (a q) (dotProduct c x) := by
  cases h
  rename_i d hd
  cases g
  rename_i y hy
  let i : Idx q := Fin.mk 0 (by have := p.order; omega)
  have e := hd.2.dot hy.2 (p.signs i) (p.cross.mp hd.1 i) (p.cross.mp hy.1 i)
  rw [join_dot] at e
  cases e
  rename_i k hk
  have diff : dotProduct d y = 2*k - dotProduct c x := by omega
  have bal := p.balance hd.1 hy.1
  rw [diff] at bal
  refine Exists.intro (k-dotProduct c x) ?_
  unfold b a at *
  apply cancel (by decide : (0:Int) < 2)
  linear_combination bal

theorem refined_sign (h : p.Rel c d) (g : Uniform (join c d)) (e : dotProduct c c = a q) :
    Signs (join c d) := by
  by_cases eq : q % 2 = 0
  . exact p.unit_sign eq h e
  have b1 := p.balance h h
  rw [e,mul_comm (b q)] at b1
  have b2 := cancel p.apos b1
  have size : dotProduct (join c d) (join c d) = 4*(q:Int) := by
    rw [join_dot,e,<- b2]
    unfold a b
    ring
  rcases g with g|g
  . let i : Idx q := Fin.mk 0 (by have := p.order; omega)
    have no := even_length g (p.signs i) (p.cross.mp h i)
    rw [size] at no
    omega
  exact odd_min g (by rw [size,Fintype.card_sum,Fintype.card_fin]; omega)

theorem refined_iff {w : Word q} :
    Iff (p.Addition w) (Exists fun c => Exists fun d =>
      And (w = join c d) (And (p.Rel c d) (And (Uniform w) (dotProduct c c = a q)))) := by
  constructor
  . intro hw
    cases split_word hw.1
    rename_i c hc
    cases hc
    rename_i d hd
    subst w
    have e := p.cross.mpr hw.2
    refine Exists.intro c (Exists.intro d (And.intro rfl (And.intro e
      (And.intro (Or.inr ?_) (p.weights e hw.1).1))))
    intro i
    rcases hw.1 i with h|h <;> omega
  intro hw
  cases hw
  rename_i c hc
  cases hc
  rename_i d hd
  rw [hd.1] at *
  exact And.intro (p.refined_sign hd.2.1 hd.2.2.1 hd.2.2.2) (p.cross.mp hd.2.1)

theorem orthogonal_additions (hw : p.Addition w) (hv : p.Addition v)
    (hne : Ne w v) (hneg : Ne w (-v)) : dotProduct w v = 0 := by
  cases (p.refined_iff.mp hw)
  rename_i c hc
  cases hc
  rename_i d hd
  cases (p.refined_iff.mp hv)
  rename_i x hx
  cases hx
  rename_i y hy
  have we := hd.1
  have ve := hy.1
  subst w
  subst v
  apply (p.orth_iff hd.2.1 hy.2.1).mpr
  have e := p.refined_integral (Exists.intro d (And.intro hd.2.1 hd.2.2.1))
    (Exists.intro y (And.intro hy.2.1 hy.2.2.1))
  apply orth_of_dvd p.apos hd.2.2.2 hy.2.2.2 e
  . intro he
    subst c
    exact hne (by rw [p.unique hd.2.1 hy.2.1])
  intro he
  subst c
  have hnegrel : p.Rel (-x) (-y) := by
    unfold Rel
    rw [mulVec_neg,mulVec_neg,show p.V.mulVec x = _ from hy.2.1]
  apply hneg
  rw [p.unique hd.2.1 hnegrel]
  funext i
  cases i <;> simp [join] <;> ring

theorem refined_many_iff : Iff p.Complete p.RefinedMany := by
  rw [p.factors_iff]
  constructor
  . intro h
    cases h
    rename_i C hc
    cases hc
    rename_i D hd
    have size (i) := (gram_dot.mp hd.1 i i).trans (ite_eq_left rfl)
    refine Exists.intro C (And.intro (fun i =>
      And.intro (Exists.intro (D i) (And.intro (hd.2 i).2 (Or.inr ?_))) (size i)) ?_)
    . intro j
      rcases (hd.2 i).1 j with e|e <;> omega
    intro i j ne
    have z := (gram_dot.mp hd.1 i j).trans (ite_eq_right ne)
    have := p.apos
    constructor
    . intro e
      rw [e,size] at z
      omega
    intro e
    rw [e,neg_dotProduct,size] at z
    omega
  intro h
  cases h
  rename_i C hc
  let D : Sq q := Matrix.of fun i => Classical.choose (hc.1 i).1
  have ok (i) : And (p.Rel (C i) (D i)) (Uniform (join (C i) (D i))) :=
    Classical.choose_spec (hc.1 i).1
  refine Exists.intro C (Exists.intro D (And.intro (gram_dot.mpr ?_) fun i =>
    And.intro (p.refined_sign (ok i).1 (ok i).2 (hc.1 i).2) (ok i).1))
  intro i j
  split
  . subst j
    exact (hc.1 i).2
  rename_i ne
  exact orth_of_dvd p.apos (hc.1 i).2 (hc.1 j).2
    (p.refined_integral (hc.1 i).1 (hc.1 j).1) (hc.2 i j ne).1 (hc.2 i j ne).2

end Pair

theorem Normal.all_lines {X : Mat n} (z : Normal X q) :
    Iff (Extends X) (Exists fun s => (z.p.pick s).RefinedMany) := by
  rw [z.transversal]
  exact exists_congr fun s => (z.p.pick s).refined_many_iff

end NearMiss.Levels.Completion
