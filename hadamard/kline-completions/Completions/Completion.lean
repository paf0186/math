import Completions.Bounds
import Completions.Patterns

namespace Completions
open PartialHad

variable {h t s u w r e : Nat} (B : Blocks h t s u)

lemma had_of_young {n : Nat} (hh : Young.H n) : Had n := by
  cases int_hadamard hh with
  | intro X hx => exact Exists.intro X (And.intro hx.1 hx.2.1)

def separated (Z : Extra h t s u) : Prop := forall i,
  Exists fun a : Fin h -> Int => Exists fun b : Fin h -> Int =>
  Exists fun y : Fin s -> Int => Exists fun z : Fin u -> Int =>
  choice a b /\ (a = 0 \/ b = 0) /\ IsSignVec y /\ IsSignVec z /\
    Z i = row B.v B.v' a b y z

/-- Every assignment of tails to separated rows has this cost. -/
theorem lower (hw : Sizes B w r e) (ht : 3 <= t) (hg : Gap B)
    (Z : Extra h t s u) (hz : separated B Z) :
    (w:Int)^3 <= 120*(t:Int)^2 * energy (stack B.A Z) := by
  have hlow : forall i, (t:Int)*h^2 <= 60*sqn (B.A.mulVec (Z i)) := by
    intro i
    obtain ha := hz i
    cases ha with
    | intro a ha =>
      cases ha with
      | intro b hb =>
        cases hb with
        | intro y hy =>
          cases hy with
          | intro z hh =>
            rw [hh.2.2.2.2]
            exact separated_lower B hg.1 hg.2 hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
  have hwid : (w:Int) = t*h + ((s:Int)+u) := by exact_mod_cast hw.width
  have hd : (s:Int)+u = 2*h + (r:Int) := by exact_mod_cast hw.deficit
  have hr : (r:Int) <= h := by exact_mod_cast hw.rs
  have hl : 2*(h:Int) <= (s:Int)+u := by linarith
  have hp : 3*(h:Int) <= (t:Int)*h := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have hw2 : (w:Int) <= 2*((t:Int)*h) := by linarith
  have hc : (w:Int)^3 <= (2*((t:Int)*h))^3 := by gcongr
  have he := mul_le_mul_of_nonneg_left (total_lower B Z hlow) (sq_nonneg (t:Int))
  have hd' := mul_le_mul_of_nonneg_right hl (show 0 <= (t:Int)^3*(h:Int)^2 by positivity)
  linarith only [hc, he, hd']

/-- A square sign completion. The prescribed rows are the entire left
summand of the row index type of the stack. -/
theorem complete (hw : Sizes B w r e) (hc : Young.H h) (ht : Young.H (s+u+e)) :
    Exists fun Z : Extra h t s u => IsSignMat (stack B.A Z) /\ separated B Z /\
      (t:Int)^2 * energy (stack B.A Z) <= 44*(w:Int)^3 := by
  have pat := patterns (t := t) hw.deficit hw.rs (had_of_young hc) (had_of_young ht)
  cases pat; rename_i a pat
  cases pat; rename_i b pat
  cases pat; rename_i y pat
  cases pat; rename_i z pat
  have hab : forall i, choice (a i) (b i) := pat.1
  have hsep := pat.2.1
  have hy : forall i, IsSignVec (y i) := pat.2.2.1
  have hz : forall i, IsSignVec (z i) := pat.2.2.2.1
  have hp := pat.2.2.2.2
  let Z : Extra h t s u := Matrix.of fun i => row B.v B.v' (a i) (b i) (y i) (z i)
  have hsign : IsSignMat Z := fun i => row_sign B.hv B.hv' (hab i) (hy i) (hz i)
  refine Exists.intro Z (And.intro (stack_sign (A := B.A) B.sign hsign) (And.intro ?_ ?_))
  next =>
    intro i
    exact Exists.intro (a i) (Exists.intro (b i) (Exists.intro (y i) (Exists.intro (z i)
      (And.intro (hab i) (And.intro (hsep i) (And.intro (hy i) (And.intro (hz i) rfl)))))))
  next =>
    apply total_upper B hw Z
    next =>
      intro i
      have pair := scaled_cross B hw.width hw.left hw.right hw.lam hw.lam'
        (hab i) (hy i) (hz i)
      exact pair.1.trans pair.2
    have he (i : Fin (s+u)) : Z i = row B.v B.v' (a i) (b i) (y i) (z i) := rfl
    simp only [energy, he, row_dot B.hv B.hv' B.ho]
    exact hp

end Completions
