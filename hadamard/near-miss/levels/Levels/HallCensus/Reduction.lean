module

public import Levels.HallCensus.Recover
import Mathlib.Tactic

/-! Reduction from the Hadamard classification to the seven marked bases. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked
open Finset _root_.Levels _root_.Levels.Hall

variable {X Y : M} {R C : Finset I} {v w : Nat}

def Based (X Y : M) (v : Nat) :=
  Exists fun z : Copy X Y => And (smalls z.r = top v) ((z.c pivot0).val = pivot v)

private theorem move_sign (a b c d : Bool) (x y : Int)
    (e : (if a = b then x else -x) = pm c * pm d * y) :
    x = pm (c ^^ a) * pm (d ^^ b) * y := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [pm] at * <;> omega

theorem transport (h : Related Y v w) (hv : pivot v < 20) (g : Based X Y w) :
    Based X Y v := by
  cases h with | intro r h =>
  cases h with | intro c h =>
  cases h with | intro a h =>
  cases h with | intro b h =>
  cases g with | intro z hz =>
    let r' := z.r.trans r.symm
    let c' := z.c.trans c.symm
    let u := fun i => z.a i ^^ a (r' i)
    let t := fun i => z.b i ^^ b (c' i)
    have e (i j : J) : Y (r' i) (c' j) =
        pm (u i) * pm (t j) * repairedBlock z.f z.g z.D i j := by
      apply move_sign
      have ee := h.1 (r' i) (c' j)
      rw [<- ee]
      simpa [r',c'] using z.eq i j
    refine Exists.intro (Copy.mk z.f z.g z.D z.fs z.e z.d z.s z.pos r' c' u t e)
      (And.intro ?_ ?_)
    . change smalls r' = top v
      ext i
      cases r'.surjective i with | intro j hj =>
        subst i
        simp only [left,top,mem_filter,mem_univ,true_and,h.2.1]
        have t : r (r' j) = z.r j := r.apply_symm_apply _
        rw [t,<- left z.r j,hz.1]
        simp [top]
    change (c' pivot0).val = pivot v
    let l : I := Fin.mk (pivot v) hv
    have t : c l = z.c pivot0 := Fin.ext ((h.2.2 l rfl).symm.trans hz.2.symm)
    have eq : c' pivot0 = l := by
      change c.symm (z.c pivot0) = l
      rw [<- t,Equiv.symm_apply_apply]
    rw [eq]

theorem from_repair (hc : Classified) (h : PositiveHallDefect X R C) :
    Exists fun b : Fin 3 => Nonempty (Copy X (H b)) := by
  cases to_orrick h with | intro w =>
  have had := w.repaired_hadamard
  cases hc _ had with | intro b eq =>
  cases eq with | intro r eq =>
  cases eq with | intro c eq =>
  cases eq with | intro u eq =>
  cases eq with | intro t eq =>
  cases w with
  | mk q er ec s f g D hmin heven hn hr hcol hs br bc sums hh he =>
    have eq4 : q = 4 := by omega
    subst q
    let neg := decide (s = -1)
    have sg : pm neg = s := by rcases hs with a|a <;> simp [neg,pm,a]
    refine Exists.intro b (Nonempty.intro
      (Copy.mk f g D sums er ec neg ?_ (er.trans r) (ec.trans c)
        (fun i => u (er i) ^^ neg) (fun j => t (ec j)) ?_))
    . intro i j
      have a := congrFun (congrFun he i) j
      change s * X (er i) (ec j) = _ at a
      rw [sg,<- a]
      rcases hs with h1|h1 <;> simp [h1]
    intro i j
    have a := congrFun (congrFun eq (er i)) (ec j)
    simp only [OrrickWitness.repaired,Matrix.smul_apply,Matrix.submatrix_apply,
      smul_eq_mul,Equiv.symm_apply_apply,signed,Matrix.of_apply] at a
    simp only [Equiv.trans_apply]
    rw [<- sg] at a
    rcases Bool.eq_false_or_eq_true (u (er i)) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (t (ec j)) with hb|hb <;>
      rcases Bool.eq_false_or_eq_true neg with hn|hn <;>
      simp [pm,ha,hb,hn] at a <;> simp [pm,ha,hb,hn] <;> omega

theorem root_lt (b : Fin 3) (v : Nat) (hv : Membership.mem (roots b) v) : pivot v < 20 := by
  have e : (roots b).toList.all (fun i => decide (pivot i < 20)) = true := by
    fin_cases b <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp e v (by simpa using hv))

theorem reduce (hc : Classified) (h : PositiveHallDefect X R C) :
    Exists fun b : Fin 3 => Exists fun v =>
      And (Membership.mem (roots b) v) (Based X (H b) v) := by
  cases from_repair hc h with | intro b e =>
  cases e with | intro z =>
    have p : (part (H b) (smalls z.r) (z.c pivot0)).card = 4 := by rw [z.cut,card]
    cases appears (h := bases b) (card z.r) p with | intro w hw =>
    cases representatives b w hw.1 with | intro v hv =>
      exact Exists.intro b (Exists.intro v (And.intro hv.1
        (transport hv.2 (root_lt _ _ hv.1)
          (Exists.intro z (And.intro hw.2.1.symm hw.2.2.symm)))))

end NearMiss.Levels.HallCensus.Marked
