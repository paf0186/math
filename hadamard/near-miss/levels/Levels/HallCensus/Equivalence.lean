module

public import Levels.Completion.Axis
public import Levels.Twenty
import Mathlib.Tactic

/-! The normalized diagonal identifies the row and column labels.
A signed equivalence must use the same permutation on both axes. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus
open Finset Cutoff _root_.Levels _root_.Levels.DistanceExamples

abbrev I := Fin 20
abbrev M := Mat 20
abbrev P := Equiv.Perm I

def field (i : I) : I := if i.val < 4 then i else Fin.mk ((i.val-4)/4) (by omega)

private theorem field_low : forall i : I, (field i).val < 4 := by decide +kernel

private theorem field_eq {i : I} (h : i.val < 4) : field i = i := by simp [field,h]

structure Aligned (X : M) : Prop where
  cutDefect : PositiveHallDefect X (cut 20) (cut 20)
  small : forall i j : I, Or (i.val < 4) (j.val < 4) ->
    Iff (X i j = -1) (field i = field j)
  block : forall i j : I, 4 <= i.val -> 4 <= j.val -> field i = field j ->
    Iff (X i j = -1) (i = j)

def Equivalent (X Y : M) : Prop :=
  Exists fun r : P => Exists fun c : P => Exists fun a => Exists fun b =>
    Y = signed (X.submatrix r c) a b

structure Matches (Y X : M) (r : P) : Prop where
  sides : forall i, Iff ((r i).val < 4) (i.val < 4)
  fields : forall i, field (r i) = r (field i)
  entries : forall i j, Y i j = X (r i) (r j)

variable {X Y : M}

private theorem defect_perm (X : M) (r c : P) (i j : I) :
    defect (X.submatrix r c) i j = defect X (r i) (r j) := by
  simp only [defect,Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.sub_apply,Matrix.submatrix_apply,
    Matrix.smul_apply,Matrix.one_apply,r.injective.eq_iff]

def CutSide (X : M) := forall i j : I, defect X i j =
  if Iff (i.val < 4) (j.val < 4) then 0 else 2

private theorem axis (r c : P) (a b : I -> Bool)
    (hx : CutSide X) (hy : CutSide (signed (X.submatrix r c) a b)) :
    And (forall i, Iff ((r i).val < 4) (i.val < 4)) (forall i, a i = a 0) := by
  have cross (i j : I) (hi : i.val < 4) (hj : 4 <= j.val) :
      And (Not (Iff ((r i).val < 4) ((r j).val < 4))) (a i = a j) := by
    have e := hy i j
    rw [Completion.signed_defect,defect_perm,hx] at e
    simp only [hi,show Not (j.val < 4) by omega,true_iff,ite_false] at e
    split_ifs at e <;> simp_all
  have zero : (r 0).val < 4 := by
    by_contra n
    let u := univ.filter (fun i : I => 4 <= i.val)
    have bnd : u.card <= (cut 20).card := by
      apply card_le_card_of_injOn r
      . intro j hj
        have hj' : 4 <= j.val := (mem_filter.mp hj).2
        have h := (cross 0 j (by decide) hj').1
        simp [cut]
        tauto
      exact r.injective.injOn
    rw [show u.card = 16 by unfold u; decide,show (cut 20).card = 4 by decide] at bnd
    contradiction
  have big (j : I) (h : 4 <= j.val) : And (Not ((r j).val < 4)) (a j = a 0) := by
    have u := cross 0 j (by decide) h
    exact And.intro (fun l => u.1 (iff_of_true zero l)) u.2.symm
  have sm (i : I) (h : i.val < 4) : And ((r i).val < 4) (a i = a 0) := by
    have u := cross i 4 h (by decide)
    have w := big 4 (by decide)
    exact And.intro (by tauto) (u.2.trans w.2)
  constructor
  . intro i
    by_cases h : i.val < 4
    . exact iff_of_true (sm i h).1 h
    exact iff_of_false (big i (by omega)).1 h
  intro i
  by_cases h : i.val < 4
  . exact (sm i h).2
  exact (big i (by omega)).2

theorem equivalence (hx : Aligned X) (hy : Aligned Y) (h : Equivalent X Y) :
    Exists fun r => Matches Y X r := by
  cases h with | intro r h =>
  cases h with | intro c h =>
  cases h with | intro a h =>
  cases h with | intro b h =>
  have row : CutSide (signed (X.submatrix r c) a b) := by
    rw [<- h]
    simpa [CutSide,cut] using hy.cutDefect.row_defect
  have col : CutSide (signed (X.transpose.submatrix c r) b a) := by
    rw [show signed (X.transpose.submatrix c r) b a = Y.transpose by
      rw [h]; ext i j; simp [signed,eq_comm]]
    simpa [CutSide,cut] using hy.cutDefect.col_defect
  have hr := axis r c a b (by simpa [CutSide,cut] using hx.cutDefect.row_defect) row
  have hc := axis c r b a (by simpa [CutSide,cut] using hx.cutDefect.col_defect) col
  have same : a 0 = b 0 := by
    by_contra ne
    have eq (j : I) (hj : j.val < 4) (nj : Ne j 0) : r 0 = c j := by
      have e : Y 0 j = -X (r 0) (c j) := by rw [h]; simp [signed,hc.2 j,ne]
      have y : Ne (Y 0 j) (-1) := fun f =>
        nj (by simpa [field,hj] using ((hy.small 0 j (Or.inl (by decide))).mp f).symm)
      have yn : Y 0 j = 1 := (hy.cutDefect.sign 0 j).resolve_right y
      have l := (hr.1 0).mpr (by decide)
      have g := (hc.1 j).mpr hj
      have k := (hx.small (r 0) (c j) (Or.inl l)).mp (by omega)
      simpa [field,l,g] using k
    have := c.injective ((eq 1 (by decide) (by decide)).symm.trans (eq 2 (by decide) (by decide)))
    contradiction
  have entries (i j : I) : Y i j = X (r i) (c j) := by rw [h]; simp [signed,hr.2 i,hc.2 j,same]
  have rf (i : I) : field (r i) = c (field i) := by
    have hi : (field i).val < 4 := field_low i
    have e := (hy.small i (field i) (Or.inr hi)).mpr (by rw [field_eq hi])
    rw [entries] at e
    have hc' := (hc.1 _).mpr hi
    have eq := (hx.small _ _ (Or.inr hc')).mp e
    exact eq.trans (field_eq hc')
  have cf (i : I) : field (c i) = r (field i) := by
    have hi : (field i).val < 4 := field_low i
    have e := (hy.small (field i) i (Or.inl hi)).mpr (by rw [field_eq hi])
    rw [entries] at e
    have hr' := (hr.1 _).mpr hi
    have eq := (hx.small _ _ (Or.inl hr')).mp e
    exact eq.symm.trans (field_eq hr')
  have low (i : I) (hi : i.val < 4) : r i = c i := by
    have g := (hr.1 i).mpr hi
    simpa [field,g,hi] using rf i
  have eq : r = c := by
    ext i : 1
    by_cases hi : i.val < 4
    . exact low i hi
    have g := (hr.1 i).not.mpr hi
    have l := (hc.1 i).not.mpr hi
    have hi' : (field i).val < 4 := by simp [field,hi]; omega
    have w : field (r i) = field (c i) := by rw [rf,cf,low _ hi']
    have e := (hy.block i i (by omega) (by omega) rfl).mpr rfl
    rw [entries] at e
    exact (hx.block _ _ (by omega) (by omega) w).mp e
  subst c
  exact Exists.intro r (Matches.mk hr.1 rf entries)

end NearMiss.Levels.HallCensus
