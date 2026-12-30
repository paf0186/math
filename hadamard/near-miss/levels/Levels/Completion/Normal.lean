module

public import Levels.Completion.Axis
import Mathlib.Tactic.Ring

/-! Every matching input is a signed and relabeled square of a pair. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset Cutoff
variable {n q : Nat} {X : Mat n} {r c : Labels q n}

theorem partner_entries (hr : Realizes X r) (hc : Realizes X.transpose c)
    (i j : Both q) : X (r (mate i)) (c j) = X (r i) (c (mate j)) := by
  unfold Realizes at hr hc
  have e := congrFun (congrFun (intertwine X) (r i)) (c j)
  rw [Matrix.mul_apply,Matrix.mul_apply,<- r.sum_comp,<- c.sum_comp] at e
  simp only [hr,defect_comm X.transpose _ (c j),hc,ite_mul,mul_ite,
    zero_mul,mul_zero,sum_ite_eq,mem_univ,ite_true] at e
  omega

theorem parts (hx : IsSign X) (hr : Realizes X r) (hc : Realizes X.transpose c)
    (hq : 2 <= q) : Exists fun p : Pair q => X = p.square r c := by
  let f : Both q -> Word q := fun i j => X (r i) (c j)
  have h (i) : Signs (f i) := fun j => hx _ _
  let V : Sq q := Matrix.of fun i => Classical.choose (split_word (h (.inl i)))
  let U : Sq q := Matrix.of fun i =>
    Classical.choose (Classical.choose_spec (split_word (h (.inl i))))
  have top (i) : f (.inl i) = join (V i) (U i) :=
    Classical.choose_spec (Classical.choose_spec (split_word (h (.inl i))))
  have bottom (i) : f (.inr i) = join (V i) (-U i) := by
    have e (j) : f (.inr i) j = f (.inl i) (mate j) :=
      partner_entries hr hc (.inl i) j
    funext j
    rw [e,top]
    cases j <;> simp [join,mate,sub_eq_add_neg]
  have dots (i j : Both q) : dotProduct (f i) (f j) =
      (if mate i = j then 4 else 0) + (if i = j then 4*(q:Int) else 0) := by
    have e := hr i j
    rw [defect_eq,dot_label _ c] at e
    have hn : (n:Int) = 4*(q:Int) := by have := label_size r; omega
    simp only [Equiv.apply_eq_iff_eq,hn] at e
    exact sub_eq_iff_eq_add.mp e
  have grams (i j : Idx q) : And
      (dotProduct (U i) (U j) = if i=j then a q else 0)
      (dotProduct (V i) (V j) = if i=j then b q else 0) := by
    have e := dots (.inl i) (.inl j)
    have d := dots (.inl i) (.inr j)
    rw [top,top,join_dot] at e
    rw [top,bottom,join_dot,dotProduct_neg] at d
    simp only [mate,Sum.elim_inl,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,ite_false] at e d
    unfold a b
    by_cases he : i=j <;> simp only [he,ite_true,ite_false] at e d <;> simp only [he,ite_true,ite_false] <;> omega
  let p : Pair q := {
    order := hq, U := U, V := V
    signs := fun i => by rw [<- top]; exact h _
    low := gram_dot.mpr (fun i j => (grams i j).1)
    high := gram_dot.mpr (fun i j => (grams i j).2)
  }
  have ep (i) : f i = p.rows i := by
    cases i with
    | inl k => exact top k
    | inr k => exact bottom k
  refine Exists.intro p ?_
  ext i j
  rw [<- r.apply_symm_apply i,<- c.apply_symm_apply j,Pair.square,label_apply,<- ep]

structure Normal (X : Mat n) (q : Nat) where
  p : Pair q
  r : Labels q n
  c : Labels q n
  u : Fin n -> Bool
  v : Fin n -> Bool
  form : signed X u v = p.square r c

theorem normalize (hx : IsSign X) (hr : Perfect X) (hc : Perfect X.transpose)
    (hn : n = 4*q) (hq : 2 <= q) : Nonempty (Normal X q) := by
  cases axis hr hn
  rename_i r hr'
  cases hr'
  rename_i u hu
  cases axis hc hn
  rename_i c hc'
  cases hc'
  rename_i v hv
  have ht : (signed X u v).transpose = signed X.transpose v u := by
    ext i j
    simp [signed,eq_comm]
  have hc1 : Realizes (signed X u v).transpose c := by rw [ht]; exact hv _
  cases parts (sign_ok u v hx) (hu v) hc1 hq
  rename_i p hp
  exact Nonempty.intro (Normal.mk p r c u v hp)

theorem Normal.transversal (z : Normal X q) : Iff (Extends X) z.p.Admits := by
  rw [sign_iff z.u z.v,z.form,z.p.choice_iff]

theorem Normal.lattice (z : Normal X q) (eq : q % 2 = 0) : Iff (Extends X)
    (Exists fun s => (z.p.pick s).Standard) := by
  rw [z.transversal]
  exact exists_congr fun s => (z.p.pick s).standard_iff eq

theorem Normal.lines (z : Normal X q) (eq : q % 2 = 0) : Iff (Extends X)
    (Exists fun s => (z.p.pick s).Many) := by
  rw [z.transversal]
  exact exists_congr fun s => (z.p.pick s).many_iff eq

end NearMiss.Levels.Completion
