import Completions.Energy

namespace Completions

open Matrix PartialHad

private def boolSign (b : Bool) : Int := if b then 1 else -1

private theorem boolSign_isSign (b : Bool) : boolSign b = 1 \/ boolSign b = -1 := by
  cases b <;> simp [boolSign]

private theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp [boolSign]

/-- One Boolean coordinate for each entry of the new rows. The uniform
distribution on this type makes the entries independent uniform signs. -/
abbrev CompletionSigns (d w : Nat) := Fin d × Fin w -> Bool

def randomCompletion {a d w : Nat} (A : Matrix (Fin a) (Fin w) Int)
    (ω : CompletionSigns d w) : Matrix (Sum (Fin a) (Fin d)) (Fin w) Int :=
  stack A (fun i j => boolSign (ω (i, j)))

private def flipEntry {d w : Nat} (p : Fin d × Fin w) :
    Equiv.Perm (CompletionSigns d w) := by
  let flip (ω : CompletionSigns d w) (q : Fin d × Fin w) :=
    if q = p then !(ω q) else ω q
  have hinv : Function.Involutive flip := by
    intro ω
    funext q
    by_cases hq : q = p <;> simp [flip, hq]
  exact { toFun := flip, invFun := flip, left_inv := hinv, right_inv := hinv }

variable {a d w : Nat} (A : Matrix (Fin a) (Fin w) Int)

private theorem entry_sign (ha : IsSignMat A) (ω : CompletionSigns d w)
    (i : Sum (Fin a) (Fin d)) (j : Fin w) :
    randomCompletion A ω i j = 1 \/ randomCompletion A ω i j = -1 := by
  cases i with
  | inl i => exact ha i j
  | inr i => exact boolSign_isSign (ω (i, j))

private theorem new_pair_sum (ha : IsSignMat A) (i : Fin d)
    (j : Sum (Fin a) (Fin d)) (hj : j ≠ Sum.inr i) :
    (Finset.univ.sum fun ω : CompletionSigns d w =>
        dotProduct (randomCompletion A ω (Sum.inr i)) (randomCompletion A ω j) ^ 2) =
      (Fintype.card (CompletionSigns d w) : Int) * w := by
  classical
  let f (ω : CompletionSigns d w) (k : Fin w) :=
    randomCompletion A ω (Sum.inr i) k * randomCompletion A ω j k
  have diag (ω : CompletionSigns d w) (k : Fin w) : f ω k * f ω k = 1 := by
    rcases sign_mul (entry_sign A ha ω (Sum.inr i) k) (entry_sign A ha ω j k) with h | h
    all_goals change f ω k = _ at h; simp [h]
  have cross {k l : Fin w} (hkl : k ≠ l) :
      (Finset.univ.sum fun ω : CompletionSigns d w => f ω k * f ω l) = 0 := by
    let e := flipEntry (i, k)
    have hflip (ω : CompletionSigns d w) : f (e ω) k * f (e ω) l = -(f ω k * f ω l) := by
      have hrow : forall r : Fin d, Sum.inr r = j -> r ≠ i := by
        rintro r rfl rfl
        exact hj rfl
      cases j with
      | inl j =>
        simp [f, e, flipEntry, randomCompletion, stack, boolSign_not, Ne.symm hkl]
      | inr j =>
        have hji := hrow j rfl
        simp [f, e, flipEntry, randomCompletion, stack, boolSign_not, Ne.symm hkl, hji]
    have he := Equiv.sum_comp e (fun ω => f ω k * f ω l)
    simp_rw [hflip, Finset.sum_neg_distrib] at he
    linarith
  have hsum (k l : Fin w) :
      (Finset.univ.sum fun ω : CompletionSigns d w => f ω k * f ω l) =
        if k = l then (Fintype.card (CompletionSigns d w) : Int) else 0 := by
    by_cases h : k = l
    · subst l
      simp [diag]
    · simp [h, cross h]
  calc
    _ = Finset.univ.sum (fun k => Finset.univ.sum fun l =>
        Finset.univ.sum fun ω : CompletionSigns d w => f ω k * f ω l) := by
      simp only [dotProduct, pow_two, f, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ω _ => by ring
    _ = _ := by simp [hsum, mul_comm]

/-- The exact expectation under independent uniform new sign rows, as
stated in the introduction to the completion paper. -/
theorem random_completion_expected_error (ha : IsSignMat A) (ho : orth A)
    (hw : w = a + d) :
    (Finset.univ.sum fun ω : CompletionSigns d w => (energy (randomCompletion A ω) : Rat)) /
        (Fintype.card (CompletionSigns d w) : Rat) =
      (w : Rat) * d * (2 * w - d - 1) := by
  classical
  let m : Int := Fintype.card (CompletionSigns d w)
  let f (ω : CompletionSigns d w) (i j : Sum (Fin a) (Fin d)) :=
    if i = j then 0 else dotProduct (randomCompletion A ω i) (randomCompletion A ω j)^2
  have old_old (i j : Fin a) :
      (Finset.univ.sum fun ω => f ω (Sum.inl i) (Sum.inl j)) = 0 := by
    have he (ω : CompletionSigns d w) (i : Fin a) :
        randomCompletion A ω (Sum.inl i) = A i := rfl
    by_cases h : i = j
    · simp [f, h]
    · simp [f, h, he, ho i j h]
  have new_old (i : Fin d) (j : Fin a) :
      (Finset.univ.sum fun ω => f ω (Sum.inr i) (Sum.inl j)) = m * w := by
    simpa [f, m] using new_pair_sum A ha i (Sum.inl j) (by simp)
  have old_new (i : Fin a) (j : Fin d) :
      (Finset.univ.sum fun ω => f ω (Sum.inl i) (Sum.inr j)) = m * w := by
    simpa [f, dotProduct_comm] using new_old j i
  have new_new (i j : Fin d) :
      (Finset.univ.sum fun ω => f ω (Sum.inr i) (Sum.inr j)) =
        m * w - (if i = j then m * w else 0) := by
    by_cases h : i = j
    · simp [f, h]
    · have hp : (Sum.inr j : Sum (Fin a) (Fin d)) ≠ Sum.inr i := by simpa using Ne.symm h
      simpa [f, h, m] using new_pair_sum A ha i (Sum.inr j) hp
  have sum_energy :
      (Finset.univ.sum fun ω : CompletionSigns d w => energy (randomCompletion A ω)) =
        m * ((w : Int) * d * (2 * w - d - 1)) := by
    calc
      _ = Finset.univ.sum (fun i => Finset.univ.sum fun j => Finset.univ.sum fun ω => f ω i j) := by
        change (Finset.univ.sum fun ω => Finset.univ.sum fun i => Finset.univ.sum fun j => f ω i j) = _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
        simp only [Fintype.sum_sum_type, old_old, old_new, new_old, new_new,
          Finset.sum_const_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, zero_add, Finset.sum_add_distrib]
        rw [hw]
        push_cast
        ring
  have hm : (Fintype.card (CompletionSigns d w) : Rat) ≠ 0 := by
    have : Nonempty (CompletionSigns d w) := ⟨fun _ => false⟩
    exact_mod_cast (Fintype.card_pos (α := CompletionSigns d w)).ne'
  apply (div_eq_iff hm).2
  rw [mul_comm]
  exact_mod_cast sum_energy

end Completions
