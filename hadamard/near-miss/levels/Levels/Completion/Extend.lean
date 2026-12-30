module

public import Levels.Completion.Square

/-! Transport completions to the original labels without changing a retained row. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset Cutoff
variable {q n : Nat} {X H : Mat n} {r : Labels q n}

def shuffle (s : Mask q) : Equiv.Perm (Both q) :=
  let f : Both q -> Both q := Sum.elim
    (fun i => if s i then Sum.inr i else Sum.inl i)
    (fun i => if s i then Sum.inl i else Sum.inr i)
  have inv : Function.LeftInverse f f := by
    rintro (i|i) <;> cases hs : s i <;> simp [f,hs]
  Equiv.mk f f inv inv

theorem Realizes.cover (h : Realizes X r) (P : Fin n -> Prop) :
    Iff (forall i j, Ne i j -> Ne (rowDot X i j) 0 -> Or (P i) (P j))
      (Exists fun s : Mask q => forall i, P (r (shuffle s (.inl i)))) := by
  classical
  constructor
  . intro hk
    let s : Mask q := fun i => if P (r (.inl i)) then false else true
    refine Exists.intro s ?_
    intro i
    have ne : Ne (r (.inl i)) (r (.inr i)) := r.injective.ne (by simp)
    have e := h (.inl i) (.inr i)
    rw [defect_eq,ite_eq_right ne,sub_zero,ite_eq_left (show mate (.inl i) = Sum.inr i from rfl)] at e
    have a := hk _ _ ne (by rw [e]; decide)
    by_cases hi : P (r (.inl i))
    . simp [shuffle,s,hi]
    simpa [shuffle,s,hi] using a.resolve_left hi
  intro hsel
  cases hsel
  rename_i s hs
  intro i j hij he
  have g := h (r.symm i) (r.symm j)
  rw [r.apply_symm_apply,r.apply_symm_apply,defect_eq,ite_eq_right hij,sub_zero] at g
  have e : mate (r.symm i) = r.symm j := by
    by_contra hne
    exact he (g.trans (ite_eq_right hne))
  rw [<- r.apply_symm_apply i,<- r.apply_symm_apply j,<- e]
  cases r.symm i with
  | inl k =>
    cases hk : s k
    . exact Or.inl (by simpa [shuffle,hk] using hs k)
    exact Or.inr (by simpa [shuffle,hk,mate] using hs k)
  | inr k =>
    cases hk : s k
    . exact Or.inr (by simpa [shuffle,hk,mate] using hs k)
    exact Or.inl (by simpa [shuffle,hk] using hs k)

theorem Realizes.kept_iff (h : Realizes X r) :
    Iff (Kept X H)
      (Exists fun s : Mask q => forall i, H (r (shuffle s (.inl i))) =
        X (r (shuffle s (.inl i)))) := by
  exact h.cover (fun i => H i = X i)

theorem label_hadamard {f : Both q -> Word q} (r c : Labels q n)
    (hs : forall i, Signs (f i))
    (ho : forall i j, Ne i j -> dotProduct (f i) (f j) = 0) :
    IsHadamard (label r c f) := by
  have hx : IsSign (label r c f) := fun i j => hs (r.symm i) (c.symm j)
  refine And.intro hx ?_
  ext i j
  rw [<- rowDot_eq_mul,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases he : i=j
  . subst j
    rw [ite_eq_left rfl,mul_one,hx.rowDot_self]
  rw [ite_eq_right he,mul_zero,<- r.apply_symm_apply i,<- r.apply_symm_apply j,
    label_dot,ho _ _ (r.symm.injective.ne he)]

namespace Pair
variable (p : Pair q)

theorem picked (s : Mask q) (i : Idx q) :
    p.rows (shuffle s (.inl i)) = (p.pick s).keep i := by
  change _ = join (p.V i) (if s i then -p.U i else p.U i)
  cases h : s i <;> simp [shuffle,h,rows,keep]

theorem fill {f : Idx q -> Word q} (hf : forall i, p.Addition (f i))
    (ho : forall i j, Ne i j -> dotProduct (f i) (f j) = 0) (r c : Labels q n) :
    IsHadamard (label r c (Sum.elim p.keep f)) := by
  apply label_hadamard
  . rintro (i|i)
    . exact p.signs i
    exact (hf i).1
  rintro (i|i) (j|j) h
  . exact (p.keep_dot i j).trans (ite_eq_right (fun e => h (congrArg Sum.inl e)))
  . exact (hf j).2 i
  . exact (dotProduct_comm _ _).trans ((hf i).2 j)
  exact ho i j (fun e => h (congrArg Sum.inr e))

theorem extract (r c : Labels q n) (hh : IsHadamard H)
    (h : forall i j, H (r (.inl i)) (c j) = p.keep i j) : p.Complete := by
  let f : Idx q -> Word q := fun i j => H (r (.inr i)) (c j)
  have e (i j : Both q) (hne : Ne i j) :
      dotProduct (fun k => H (r i) (c k)) (fun k => H (r j) (c k)) = 0 := by
    rw [<- dot_label,hh.rowDot_eq,ite_eq_right (r.injective.ne hne)]
  refine Exists.intro f (And.intro (fun i => And.intro (fun j => hh.1 _ _) ?_)
    (fun i j hij => e (.inr i) (.inr j) (fun g => hij (Sum.inr.inj g))))
  intro k
  have h1 := e (.inl k) (.inr i) (by simp)
  simp only [h] at h1
  exact h1

theorem choice_iff (r c : Labels q n) :
    Iff (Extends (p.square r c)) p.Admits := by
  constructor
  . intro h
    cases h
    rename_i H hh
    cases (p.square_realizes r c).kept_iff.mp hh.2
    rename_i s hs
    refine Exists.intro s ((p.pick s).extract ((shuffle s).trans r) c hh.1 ?_)
    intro i j
    rw [Equiv.trans_apply,hs,square,label_apply,p.picked]
  intro h
  cases h
  rename_i s hs
  cases hs
  rename_i f hf
  let R := (shuffle s).trans r
  refine Exists.intro _ (And.intro ((p.pick s).fill hf.1 hf.2 R c)
    ((p.square_realizes r c).kept_iff.mpr (Exists.intro s ?_)))
  intro i
  funext j
  rw [<- c.apply_symm_apply j,square,label_apply,p.picked]
  exact label_apply R c (Sum.elim (p.pick s).keep f) (.inl i) _

theorem no_extension (eq : q % 2 = 0)
    (table : forall s : Mask q, Exists fun w : Vec q => And (forall i, w i % 2 = 1)
      (And (dotProduct w w < 2*(q:Int)*a q)
        (forall j, Dvd.dvd (a q) (univ.sum fun i =>
          p.U i j * (if s i then -dotProduct (p.V i) w else dotProduct (p.V i) w)))))
    (r c : Labels q n) :
    And (IsSign (p.square r c)) (And (Perfect (p.square r c))
      (And (Perfect (p.square r c).transpose) (Not (Extends (p.square r c))))) := by
  have hp := p.both_perfect r c
  exact And.intro hp.1 (And.intro hp.2.1 (And.intro hp.2.2
    fun h => p.obstruction eq table ((p.choice_iff r c).mp h)))

end Pair
end NearMiss.Levels.Completion
