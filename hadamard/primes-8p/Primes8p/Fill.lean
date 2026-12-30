import Primes8p.Basic
import Young.Auxiliary

open Matrix Finset
noncomputable section
namespace Young.Primes8p

def walsh : Matrix Bool Bool Real := of fun i j => if i && j then -1 else 1

theorem walshHad : walsh.IsHadamard := by
  refine IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
  . intro i j
    cases i <;> cases j <;> simp [walsh, Unitary.mem_iff]
  . ext i j
    cases i <;> cases j <;>
      norm_num [walsh, Matrix.mul_apply, Fintype.sum_bool]
  . apply IsRegular.of_ne_zero
    simp

theorem square {x : Real} (h : Membership.mem (unitary Real) x) : x*x = 1 := by
  simpa using h.1

theorem double {b : Nat} (h : H b) : Tiled b := by
  refine h.elim fun A ha => Exists.intro _ (And.intro (ha.kronecker walshHad) ?_)
  intro i j
  have s := square (ha.apply_mem i j)
  simp [walsh, s]

private theorem rowInner {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I Real} (h : A.IsHadamard) (i j : I) :
    univ.sum (fun k => A i k * A j k) =
      if i = j then (Fintype.card I : Real) else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
    congrArg (fun M : Matrix I I Real => M i j) h.mul_conjTranspose

variable {t b : Nat}

private def entry (W : Rows (Fin (t*b)) t b)
    (A : Matrix (Prod (Fin b) Bool) (Prod (Fin b) Bool) Real)
    (i : Prod (Fin (t*b)) Bool) (k : Fin t) (j : Prod (Fin b) Bool) :=
  W.sign i.1 k * A (W.pos i.1 k, i.2) j

private theorem oneLabel (W : Rows (Fin (t*b)) t b)
    {A : Matrix (Prod (Fin b) Bool) (Prod (Fin b) Bool) Real}
    (ha : A.IsHadamard) (i j : Prod (Fin (t*b)) Bool) (k : Fin t) :
    univ.sum (fun x => entry W A i k x * entry W A j k x) =
    (if i.2 = j.2 then (b : Real)*2 else 0) *
      (if W.pos i.1 k = W.pos j.1 k then W.sign i.1 k * W.sign j.1 k else 0) := by
  let u := (W.pos i.1 k, i.2)
  let v := (W.pos j.1 k, j.2)
  have fact (x) : entry W A i k x * entry W A j k x =
      W.sign i.1 k * W.sign j.1 k * (A u x * A v x) := by
    unfold entry u v
    ring
  simp_rw [fact]
  rw [<- Finset.mul_sum, rowInner ha]
  by_cases bits : i.2 = j.2 <;> by_cases pos : W.pos i.1 k = W.pos j.1 k <;>
    simp [u, v, bits, pos]; ring

/-- For each label the copies of a column select a whole row pair of A. -/
theorem duplicate (w : R t b) (h : Tiled b) : Tiled (t*b) := by
  refine w.elim fun W => h.elim fun A hh => ?_
  have ha := hh.1
  have cells := hh.2
  by_cases zero : t*b = 0
  . rw [zero]
    refine Exists.intro 0 (And.intro ?_ ?_)
    . constructor
      . intro i
        exact Fin.elim0 i.1
      . exact Subsingleton.elim _ _
      . exact Subsingleton.elim _ _
    . intro i
      exact Fin.elim0 i
  let e : Equiv (Fin (t*b)) (Prod (Fin t) (Fin b)) := finProdFinEquiv.symm
  let M : Matrix (Prod (Fin (t*b)) Bool) (Prod (Fin (t*b)) Bool) Real :=
    of fun i j => entry W A i (e j.1).1 ((e j.1).2, j.2)
  refine Exists.intro M (And.intro (IsHadamard.of_mul_conjTranspose ?_ ?_ ?_) ?_)
  . intro i j
    exact Submonoid.mul_mem _ (W.unit _ _) (ha.apply_mem _ _)
  . ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, M, of_apply]
    rw [Fintype.sum_prod_type, <- Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    have pair (k : Fin t) : univ.sum (fun l => univ.sum (fun c =>
        entry W A i k (l,c) * entry W A j k (l,c))) =
        (if i.2 = j.2 then (b : Real)*2 else 0) *
        (if W.pos i.1 k = W.pos j.1 k then W.sign i.1 k * W.sign j.1 k else 0) := by
      simpa only [Fintype.sum_prod_type] using oneLabel W ha i j k
    simp_rw [pair]
    rw [<- Finset.mul_sum]
    cases i with | mk i d =>
    cases j with | mk j f =>
    by_cases eq : i = j
    . subst j
      have s (k) := square (W.unit i k)
      by_cases bits : d = f <;> simp [bits, s]; ring
    . simp [eq, W.orth i j eq]
  . apply IsRegular.of_ne_zero
    simpa using zero
  . intro i j
    let k := (e j).1
    let l := (e j).2
    have s := square (W.unit i k)
    have fac (x y z u a : Real) :
        a*x*(a*y)*(a*z)*(a*u) = (a*a)*(a*a)*(x*y*z*u) := by ring
    simp only [M, of_apply, entry]
    rw [fac, cells, s]
    norm_num

end Young.Primes8p
