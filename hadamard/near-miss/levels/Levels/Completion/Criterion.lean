module

public import Levels.Completion.Units
import Mathlib.Tactic.Linarith

/-! A criterion for any q, and two equivalent tests for even q. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Pair
open Matrix Finset
variable {q : Nat} {c d x y : Vec q} (p : Pair q)

def Complete :=
  Exists fun f : Idx q -> Word q => And (forall i, p.Addition (f i))
    (forall i j, Ne i j -> dotProduct (f i) (f j) = 0)

def Factors :=
  Exists fun C : Sq q => Exists fun D : Sq q => And (Gram C (a q))
    (forall i, And (Signs (join (C i) (D i))) (p.Rel (C i) (D i)))

theorem orth_iff (h : p.Rel c d) (g : p.Rel x y) :
    Iff (dotProduct (join c d) (join x y) = 0) (dotProduct c x = 0) := by
  have e := p.balance h g
  rw [join_dot]
  constructor
  . intro he
    have hq : 0 < a q + b q := add_pos p.apos bpos
    apply cancel hq
    rw [add_mul,e,<- mul_add,show dotProduct c x + dotProduct d y = 0 by omega,mul_zero,mul_zero]
  intro he
  rw [he,mul_zero] at e
  have hd : dotProduct d y = 0 := cancel p.apos (by rw [mul_zero]; exact e.symm)
  rw [he,hd]
  decide

theorem factors_iff : Iff p.Complete p.Factors := by
  constructor
  . intro h
    cases h
    rename_i f hf
    have sw (i) := split_word (hf.1 i).1
    let C : Sq q := Matrix.of fun i => Classical.choose (sw i)
    let D : Sq q := Matrix.of fun i => Classical.choose (Classical.choose_spec (sw i))
    have e (i) : f i = join (C i) (D i) :=
      Classical.choose_spec (Classical.choose_spec (sw i))
    have add (i) : p.Addition (join (C i) (D i)) := by rw [<- e]; exact hf.1 i
    have rel (i) := p.cross.mpr (add i).2
    refine Exists.intro C (Exists.intro D (And.intro (gram_dot.mpr ?_)
      fun i => And.intro (add i).1 (rel i)))
    intro i j
    by_cases he : i = j
    . subst j
      rw [ite_eq_left rfl]
      exact (p.weights (rel i) (add i).1).1
    rw [ite_eq_right he]
    apply (p.orth_iff (rel i) (rel j)).mp
    rw [<- e,<- e]
    exact hf.2 i j he
  intro h
  cases h
  rename_i C hc
  cases hc
  rename_i D hd
  refine Exists.intro (fun i => join (C i) (D i)) (And.intro
    (fun i => And.intro (hd.2 i).1 (p.cross.mp (hd.2 i).2)) ?_)
  intro i j hij
  exact (p.orth_iff (hd.2 i).2 (hd.2 j).2).mpr ((gram_dot.mp hd.1 i j).trans (ite_eq_right hij))

def HasBasis := Exists fun C : Sq q => And (Gram C (a q)) (forall i, p.L (C i))
def Many := Exists fun C : Sq q => And (forall i, p.UnitLine (C i))
  (forall i j, Ne i j -> And (Ne (C i) (C j)) (Ne (C i) (-C j)))

theorem basis_iff (eq : q % 2 = 0) : Iff p.Complete p.HasBasis := by
  rw [p.factors_iff]
  constructor
  . intro h
    cases h
    rename_i C hc
    cases hc
    rename_i D hd
    exact Exists.intro C (And.intro hd.1 fun i => p.mem.mpr (Exists.intro _ (hd.2 i).2))
  intro h
  cases h
  rename_i C hc
  let D : Sq q := Matrix.of fun i => Classical.choose (p.mem.mp (hc.2 i))
  have r (i) : p.Rel (C i) (D i) := Classical.choose_spec (p.mem.mp (hc.2 i))
  exact Exists.intro C (Exists.intro D (And.intro hc.1 fun i =>
    And.intro (p.unit_sign eq (r i) ((gram_dot.mp hc.1 i i).trans (ite_eq_left rfl))) (r i)))

theorem many_iff (eq : q % 2 = 0) : Iff p.Complete p.Many := by
  rw [p.basis_iff eq]
  constructor
  . intro h
    cases h
    rename_i C hc
    have d (i) := (gram_dot.mp hc.1 i i).trans (ite_eq_left rfl)
    refine Exists.intro C (And.intro (fun i => And.intro (hc.2 i) (d i)) ?_)
    intro i j hne
    have e := (gram_dot.mp hc.1 i j).trans (ite_eq_right hne)
    have := p.apos
    constructor
    . intro h
      rw [h,d] at e
      omega
    intro h
    rw [h,neg_dotProduct,d] at e
    omega
  intro h
  cases h
  rename_i C hc
  refine Exists.intro C (And.intro (gram_dot.mpr ?_) fun i => (hc.1 i).1)
  intro i j
  split
  . subst j
    exact (hc.1 i).2
  rename_i h
  exact p.orth eq (hc.1 i) (hc.1 j) (hc.2 i j h).1 (hc.2 i j h).2

/-- A linear isometry of the standard integer lattice onto L, after scaling. -/
def Standard := Exists fun M : Sq q => And
  (forall x y, dotProduct (M.mulVec x) (M.mulVec y) = a q * dotProduct x y)
  (forall c, Iff (p.L c) (Exists fun x => M.mulVec x = c))

theorem standard_iff (eq : q % 2 = 0) : Iff p.Complete p.Standard := by
  rw [p.basis_iff eq]
  constructor
  . intro h
    cases h
    rename_i C hc
    have ht := hc.1.dual (ne_of_gt p.apos)
    refine Exists.intro C.transpose (And.intro (ht.dot (ne_of_gt p.apos)) ?_)
    intro c
    constructor
    . intro h
      have div (i) := p.integral eq (hc.2 i) h
      let x : Vec q := fun i => Classical.choose (div i)
      have he : C.mulVec c = HSMul.hSMul (a q) x := funext fun i => Classical.choose_spec (div i)
      refine Exists.intro x (cancel_vec p.apos ?_)
      unfold Gram at ht
      rw [transpose_transpose] at ht
      rw [<- mulVec_smul, <- he, mulVec_mulVec, ht, smul_mulVec, one_mulVec]
    intro h
    cases h
    rename_i x hx
    subst c
    have hd : p.Dual (C.transpose.mulVec x) 1 := by
      intro y hy
      rw [one_mul,dotProduct_comm,dotProduct_transpose_mulVec]
      exact dvd_sum fun i _ => dvd_mul_of_dvd_right (p.integral eq (hc.2 i) hy) _
    cases (p.self_dual eq _ (show (0:Int)<1 by decide)).mp hd
    rename_i y hy
    rw [hy.2,one_smul]
    exact hy.1
  intro h
  cases h
  rename_i M hm
  have e (i) : M.mulVec (Pi.single i 1) = M.transpose i := by
    rw [mulVec_single_one]
    rfl
  refine Exists.intro M.transpose (And.intro (gram_dot.mpr ?_)
    fun i => (hm.2 _).mpr (Exists.intro _ (e i)))
  intro i j
  rw [<- e,<- e,hm.1,single_dotProduct,one_mul,Pi.single_apply]
  split <;> simp

end NearMiss.Levels.Completion.Pair
