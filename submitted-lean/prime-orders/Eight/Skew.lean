import OddPart.Assembly
import Mathlib.Data.Nat.Factorization.Basic

/- Young 2612.10047, Lemma 3.1(i). Keep the anticommuting partner
through doubling, so we can use the binary construction at every step. -/
namespace Young.Eight
open OddPart Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {r a : Nat}

theorem seedSkew (s : Family I r) : Skew s.u (16^r-1) := by
  refine Skew.mk (Weight.mk ?entries ?gram) s.ut
  case entries =>
    intro i j
    have h := s.uEntry i j
    split at h
    . exact Or.inl h
    . exact Or.inr h
  rw [s.ut, mul_neg, s.uu, <- neg_smul, Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide))]
  simp

theorem conferencePair (m : Masks a r) (s : Family I r) :
    Pair (Masks.U s + m.K s Finset.univ) (m.H s) (16^r*(2*a+1)-1) := by
  let U : Sq (Prod I (OddPart.Cycle a)) := Masks.U s
  have u : Skew U (16^r-1) := by
    simpa [U, Masks.U] using (seedSkew s).kron (symOne (I := OddPart.Cycle a))
  have dis : Apart U (m.K s Finset.univ) := by
    intro (i,x) (j,y)
    by_cases e : x = y
    . subst y
      exact Or.inr (m.K_same s _ i j x)
    . left
      simp [U, Masks.U, e]
  have t (i : Fin r) : Anti U (m.term s i) :=
    (s.ul i).kronL (by rw [one_mul, mul_one])
  have tt (i : Fin r) : Anti U (m.term s i)^T := by
    have z := (t i).tr
    rw [u.tr] at z
    simpa using z.negL
  have uk : Anti U (m.K s Finset.univ) := by
    rw [Masks.K_eq]
    exact Anti.sumR fun i _ => ((t i).symm.subL (tt i).symm).symm
  have uh : Anti U (m.H s) := by
    rw [Masks.H_eq]
    exact (s.uc.kronL rfl).addR (Anti.sumR fun i _ => (t i).addR (tt i))
  have sk := u.add (m.skew s Finset.univ m.norm) dis uk
  have e : 16^r-1+2*16^r*a = 16^r*(2*a+1)-1 := by
    have pos : 0 < 16^r := by positivity
    rw [show 16^r*(2*a+1) = 2*16^r*a+16^r by ring]
    omega
  rw [e] at sk
  exact Pair.mk sk (m.H_hadamard s) (m.H_symm s) (uh.addL (m.K_anti_H s _))

theorem oddConference (m : Masks a r) : HasPair (16^r*(2*a+1)) (16^r*(2*a+1)-1) := by
  cases families r with | intro T t =>
  cases t with | intro f t =>
  cases t with | intro d t =>
  cases t with | intro s =>
  exact (conferencePair m s).exists_fin (by simp [s.size, OddPart.Cycle])

theorem doubleConference {n : Nat} (pos : 0 < n) (p : HasPair n (n-1)) (j : Nat) :
    HasPair (2^j*n) (2^j*n-1) := by
  induction j with
  | zero => simpa using p
  | succ j ih =>
    cases ih with | intro A h =>
    cases h with | intro W hw =>
    have q := hw.high (Fintype.card_fin _)
    have hn : 0 < 2^j*n := by positivity
    rw [show 2^j*n-1+2^j*n = 2^(j+1)*n-1 by rw [pow_succ', mul_assoc]; omega] at q
    exact q.exists_fin (by simp [pow_succ', mul_assoc])

theorem conference_of_masks {x n : Nat} (pos : 0 < n) (nx : n <= x)
    (dv : Dvd.dvd (16^r) n)
    (masks : forall a : Nat, 2*a+1 <= x -> Nonempty (Masks a r)) : HasPair n (n-1) := by
  cases dv with | intro t eq =>
  have tpos : 0 < t := Nat.pos_of_mul_pos_left (show 0 < 16^r*t by rw [<- eq]; exact pos)
  cases Nat.exists_eq_two_pow_mul_odd tpos.ne' with | intro j h =>
  cases h with | intro q h =>
  cases h.1 with | intro a ha =>
  have order : n = 2^j*(16^r*(2*a+1)) := by rw [eq, h.2, ha]; ring
  have le : 2*a+1 <= n := by
    rw [order]
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16^r)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  cases masks a (le.trans nx) with | intro m =>
  rw [order]
  exact doubleConference (by positivity) (oddConference m) _

/-- Skewness and weight n-1 force every off-diagonal entry to be a sign. -/
theorem conferenceEntries {n : Nat} {A : Sq (Fin n)} (h : Skew A (n-1)) :
    SkewEntries A := by
  intro i j
  have z : A i i = 0 := by
    have t : A i i = -A i i := congrArg (fun X : Sq (Fin n) => X i i) h.tr
    omega
  split
  . next e => subst j; exact z
  next ne =>
    rcases h.entries i j with zero | signed
    . exfalso
      let f (k : Fin n) := A i k * A i k
      let b (k : Fin n) : Int := if i = k then 0 else 1
      have le (k : Fin n) (_ : Membership.mem Finset.univ k) : f k <= b k := by
        by_cases eq : i = k
        . subst k; simp [f, b, z]
        rcases h.entries i k with e | e | e <;> simp [f, b, e, eq]
      have lt : Finset.univ.sum f < Finset.univ.sum b :=
        Finset.sum_lt_sum le (Exists.intro j (And.intro (Finset.mem_univ j)
          (by simp [zero, ne])))
      have gram := congrArg (fun X : Sq (Fin n) => X i i) h.gram
      have sumf : Finset.univ.sum f = ((n-1 : Nat) : Int) := by
        simpa [f, Matrix.mul_apply] using gram
      have sumb : Finset.univ.sum b = (n : Int)-1 := by
        have e (k : Fin n) : b k = 1 - if i = k then (1 : Int) else 0 := by
          unfold b; split <;> decide
        simp [e, Finset.sum_sub_distrib]
      rw [sumf, sumb] at lt
      omega
    exact signed

end Young.Eight
