import Eight.First
import Eight.Corrections

/- Young 2612.10047, Sections 4.1 and 4.2. -/
namespace Young.Eight
open OddPart Matrix
open scoped Classical

variable {I L : Type} [Fintype I] [DecidableEq I] [DecidableEq L]
  {A : Sq I} {n : Nat}

def seen (A : Sq I) (lab : I -> L) (i : I) (l : L) : Prop :=
  Exists fun j => lab j = l /\ A i j <> 0

def UniqueLabels (A : Sq I) (lab : I -> L) : Prop :=
  forall i j k, A i j <> 0 -> A i k <> 0 -> lab j = lab k -> j = k

theorem toPattern {lab : I -> L} (h : Weight A n) (ok : UniqueLabels A lab) :
    Pattern n (seen A lab) := by
  refine Exists.intro (A.map fun x => (x : Real)) (Exists.intro lab ?_)
  refine And.intro ?gram (And.intro ?sign ?inc)
  case gram =>
    ext i j
    have g := congrArg (fun M : Sq I => (M i j : Real)) h.gram
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using g
  case sign =>
    intro i j
    rcases h.entries i j with z | z | z <;> simp [z, Unitary.mem_iff]
  case inc =>
    intro i l
    by_cases p : seen A lab i l
    . rw [ite_eq_left p]
      cases p with | intro j hj =>
      rw [Finset.sum_eq_single j]
      . rcases h.entries i j with z | z | z
        . exact (hj.2 z).elim
        all_goals simp [hj.1, z]
      . intro k _ ne
        by_cases q : lab k = l
        . have z : A i k = 0 := by
            by_contra nz
            exact ne (ok i k j nz hj.2 (q.trans hj.1.symm))
          simp [z]
        . simp [q]
      . simp
    rw [ite_eq_right p]
    apply Finset.sum_eq_zero
    intro j _
    by_cases q : lab j = l
    . have z : A i j = 0 := by
        by_contra nz
        exact p (Exists.intro j (And.intro q nz))
      simp [z]
    . simp [q]

omit [Fintype I] [DecidableEq L] in
theorem borderedLabels {l r : I -> L} (il : Function.Injective l)
    (ir : Function.Injective r) (both : forall i j, l i = r j -> i = j)
    (zero : forall i, A i i = 0) : UniqueLabels (bordered A) (Sum.elim l r) := by
  have diff (i j : I) (a : A i j <> 0) (b : (1 : Sq I) i j <> 0) : False := by
    by_cases eq : i = j
    . subst j; exact a (zero i)
    . exact b (Matrix.one_apply_ne eq)
  rintro (i|i) (j|j) (k|k) a b eq
  . exact congrArg Sum.inl (il eq)
  . cases both j k eq
    exact (diff i j a b).elim
  . have same := both k j eq.symm
    subst k
    exact (diff i j b a).elim
  . exact congrArg Sum.inr (ir eq)
  . exact congrArg Sum.inl (il eq)
  . cases both j k eq
    exact (diff i j b a).elim
  . have same := both k j eq.symm
    subst k
    exact (diff i j a b).elim
  . exact congrArg Sum.inr (ir eq)

abbrev Position (Q l : Nat) := Prod (Prod (Fin Q) (Fin l)) (Fin 2)

theorem Dimensions.firstPattern {x k start e u Q : Nat}
    (h : Dimensions x k start n e u Q) (f : First Q (D k*e/2) u)
    {l r : Position Q (D k*e/2) -> L} (il : Function.Injective l)
    (ir : Function.Injective r) (both : forall i j, l i = r j -> i = j) :
    Pattern n (seen (bordered (f.core *K W2)) (Sum.elim l r)) := by
  apply toPattern (h.firstWeight f)
  apply borderedLabels il ir both
  intro i
  exact missingPair f.skew i.1 i.2 i.2

end Young.Eight
