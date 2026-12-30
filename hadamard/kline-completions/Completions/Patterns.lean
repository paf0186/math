import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace Completions

open Matrix

/-- A sign matrix with pairwise orthogonal rows. -/
def Had (m : Nat) : Prop :=
  Exists fun H : Matrix (Fin m) (Fin m) Int =>
    (forall i j, H i j = 1 \/ H i j = -1) /\
    (forall i j, Ne i j -> dotProduct (H i) (H j) = 0)

private theorem had_dot {m : Nat} (H : Matrix (Fin m) (Fin m) Int)
    (hSign : forall i j, H i j = 1 \/ H i j = -1)
    (hOrth : forall i j, Ne i j -> dotProduct (H i) (H j) = 0)
    (i j : Fin m) :
    dotProduct (H i) (H j) = if i = j then (m : Int) else 0 := by
  split_ifs with hij
  next =>
    subst j
    calc
      dotProduct (H i) (H i) = Finset.univ.sum (fun _ : Fin m => (1 : Int)) := by
        apply Finset.sum_congr rfl
        intro k _
        rcases hSign i k with hk | hk <;> simp [hk]
      _ = (m : Int) := by simp
  next =>
    exact hOrth i j hij

-- Count the two ordered pairs for each row repeated once.
private theorem repeated_energy {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (repeatRow : Function.Embedding J I) (w : Int) :
    (Finset.univ.sum fun i : Sum I J => Finset.univ.sum fun j : Sum I J =>
      if i = j then 0 else
        if i.elim id repeatRow = j.elim id repeatRow then w else 0) =
      2 * (Fintype.card J : Int) * w := by
  let energy (i j : Sum I J) : Int :=
    if i = j then 0 else if i.elim id repeatRow = j.elim id repeatRow then w else 0
  have hOriginal (i j : I) : energy (Sum.inl i) (Sum.inl j) = 0 := by
    change (if (Sum.inl i : Sum I J) = Sum.inl j then 0 else if i = j then w else 0) = 0
    by_cases hij : i = j <;> simp [hij]
  have hSurplus (i j : J) : energy (Sum.inr i) (Sum.inr j) = 0 := by
    change (if (Sum.inr i : Sum I J) = Sum.inr j then 0 else
      if repeatRow i = repeatRow j then w else 0) = 0
    by_cases hij : i = j <;> simp [hij, repeatRow.injective.eq_iff]
  have hForward (i : I) (j : J) :
      energy (Sum.inl i) (Sum.inr j) = if i = repeatRow j then w else 0 := by
    change (if (Sum.inl i : Sum I J) = Sum.inr j then 0 else
      if i = repeatRow j then w else 0) = _
    rw [ite_eq_right Sum.inl_ne_inr]
  have hBackward (i : J) (j : I) :
      energy (Sum.inr i) (Sum.inl j) = if repeatRow i = j then w else 0 := by
    change (if (Sum.inr i : Sum I J) = Sum.inl j then 0 else
      if repeatRow i = j then w else 0) = _
    rw [ite_eq_right Sum.inr_ne_inl]
  change (Finset.univ.sum fun i => Finset.univ.sum fun j => energy i j) = _
  simp only [Fintype.sum_sum_type, hOriginal, hSurplus, hForward, hBackward,
    Finset.sum_add_distrib, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

-- Removing e columns from orthogonal sign rows leaves a dot of size at most e.
private theorem truncated_dot_sq {d e : Nat}
    (T : Matrix (Fin (d + e)) (Fin (d + e)) Int)
    (hSign : forall i j, T i j = 1 \/ T i j = -1)
    (hOrth : forall i j, Ne i j -> dotProduct (T i) (T j) = 0)
    {i j : Fin d} (hij : Ne i j) :
    (dotProduct (fun k : Fin d => T (i.castAdd e) (k.castAdd e))
      (fun k : Fin d => T (j.castAdd e) (k.castAdd e)))^2 <= (e : Int)^2 := by
  let term (k : Fin (d + e)) := T (i.castAdd e) k * T (j.castAdd e) k
  have hFull : Finset.univ.sum term = 0 := by
    apply hOrth
    intro h
    exact hij (Fin.castAdd_inj.mp h)
  rw [Fin.sum_univ_add] at hFull
  have hDeleted (k : Fin e) : -(1 : Int) <= term (k.natAdd d) /\
      term (k.natAdd d) <= 1 := by
    rcases hSign (i.castAdd e) (k.natAdd d) with hi | hi <;>
      rcases hSign (j.castAdd e) (k.natAdd d) with hj | hj <;>
      norm_num [term, hi, hj]
  have hLower := Finset.sum_le_sum (fun k (_ : Membership.mem Finset.univ k) => (hDeleted k).1)
  have hUpper := Finset.sum_le_sum (fun k (_ : Membership.mem Finset.univ k) => (hDeleted k).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_neg, mul_one] at hLower hUpper
  apply sq_le_sq'
  next =>
    change -(e : Int) <= Finset.univ.sum (fun k : Fin d => term (k.castAdd e))
    linarith
  next =>
    change Finset.univ.sum (fun k : Fin d => term (k.castAdd e)) <= (e : Int)
    linarith

/--
Use each row of a Hadamard matrix of order h in each of the two orthogonal
core directions. Repeat r of the patterns in the first direction. The tails
come from the first s+u rows and columns of a Hadamard matrix of order s+u+e.

The sum counts ordered pairs of distinct added rows. Its first term comes
from the repeated core patterns and its second term from truncating the tails.
-/
theorem patterns {h t s u r e : Nat} (hr : s + u = 2 * h + r) (hrh : r <= h)
    (hc : Had h) (ht : Had (s + u + e)) :
    Exists fun a : Fin (s + u) -> Fin h -> Int =>
    Exists fun b : Fin (s + u) -> Fin h -> Int =>
    Exists fun y : Fin (s + u) -> Fin s -> Int =>
    Exists fun z : Fin (s + u) -> Fin u -> Int =>
    (forall i j, (a i j = 0 /\ (b i j = 1 \/ b i j = -1)) \/
      (b i j = 0 /\ (a i j = 1 \/ a i j = -1))) /\
    (forall i, a i = 0 \/ b i = 0) /\
    (forall i j, y i j = 1 \/ y i j = -1) /\
    (forall i j, z i j = 1 \/ z i j = -1) /\
    (Finset.univ.sum fun i => Finset.univ.sum fun j =>
      if i = j then 0 else ((t : Int) * (dotProduct (a i) (a j) + dotProduct (b i) (b j))
        + dotProduct (y i) (y j) + dotProduct (z i) (z j))^2) <=
      4 * (r : Int) * ((t : Int) * h)^2 + 2 * ((s : Int) + u)^2 * (e : Int)^2 := by
  cases hc
  rename_i H hH
  cases hH
  rename_i hSign hOrth
  cases ht
  rename_i T hT
  cases hT
  rename_i hTailSign hTailOrth
  let rows : Equiv (Fin (s + u)) (Sum (Sum (Fin h) (Fin h)) (Fin r)) :=
    (finCongr (show s + u = (h + h) + r by omega)).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))
  let repeatRow : Function.Embedding (Fin r) (Sum (Fin h) (Fin h)) :=
    (Fin.castLEEmb hrh).trans Function.Embedding.inl
  let key (i : Fin (s + u)) : Sum (Fin h) (Fin h) := (rows i).elim id repeatRow
  let aBase (i : Sum (Fin h) (Fin h)) : Fin h -> Int := i.elim H (fun _ _ => 0)
  let bBase (i : Sum (Fin h) (Fin h)) : Fin h -> Int := i.elim (fun _ _ => 0) H
  let a (i : Fin (s + u)) := aBase (key i)
  let b (i : Fin (s + u)) := bBase (key i)
  let y (i : Fin (s + u)) (j : Fin s) := T (i.castAdd e) ((j.castAdd u).castAdd e)
  let z (i : Fin (s + u)) (j : Fin u) := T (i.castAdd e) ((j.natAdd s).castAdd e)
  refine Exists.intro a (Exists.intro b (Exists.intro y (Exists.intro z ?_)))
  refine And.intro ?_ (And.intro ?_ (And.intro (fun i j => hTailSign _ _)
    (And.intro (fun i j => hTailSign _ _) ?_)))
  next =>
    intro i j
    cases hk : key i with
    | inl k =>
      exact Or.inr (And.intro (by simp [b, bBase, hk, Sum.elim])
        (by simpa [a, aBase, hk, Sum.elim] using hSign k j))
    | inr k =>
      exact Or.inl (And.intro (by simp [a, aBase, hk, Sum.elim])
        (by simpa [b, bBase, hk, Sum.elim] using hSign k j))
  next =>
    intro i
    cases hk : key i with
    | inl k => exact Or.inr (by simp [b, bBase, hk, Sum.elim])
    | inr k => exact Or.inl (by simp [a, aBase, hk, Sum.elim])
  let coreDot (i j : Fin (s + u)) : Int :=
    (t : Int) * (dotProduct (a i) (a j) + dotProduct (b i) (b j))
  let tailDot (i j : Fin (s + u)) : Int := dotProduct (y i) (y j) + dotProduct (z i) (z j)
  have hBase (i j : Sum (Fin h) (Fin h)) :
      dotProduct (aBase i) (aBase j) + dotProduct (bBase i) (bBase j) =
        if i = j then (h : Int) else 0 := by
    cases i <;> cases j <;>
      simp [aBase, bBase, Sum.elim, dotProduct_zero', zero_dotProduct', had_dot H hSign hOrth]
  have hCoreDot (i j : Fin (s + u)) :
      coreDot i j = if key i = key j then (t : Int) * h else 0 := by
    simp [coreDot, a, b, hBase, mul_ite]
  have hCoreEnergy :
      (Finset.univ.sum fun i => Finset.univ.sum fun j =>
        if i = j then 0 else (coreDot i j)^2) = 2 * (r : Int) * ((t : Int) * h)^2 := by
    simp_rw [hCoreDot, apply_ite (fun x : Int => x^2), zero_pow (by decide : Ne 2 0)]
    let energy (i j : Sum (Sum (Fin h) (Fin h)) (Fin r)) : Int :=
      if i = j then 0 else
        if i.elim id repeatRow = j.elim id repeatRow then ((t : Int) * h)^2 else 0
    calc
      _ = Finset.univ.sum (fun i => Finset.univ.sum fun j => energy (rows i) (rows j)) := by
        simp [energy, key]
      _ = Finset.univ.sum (fun i => Finset.univ.sum fun j => energy i j) := by
        simp_rw [fun i => Equiv.sum_comp rows (energy (rows i))]
        exact Equiv.sum_comp rows (fun i => Finset.univ.sum (energy i))
      _ = _ := by simpa only [energy, Fintype.card_fin] using
        repeated_energy repeatRow (((t : Int) * h)^2)
  have hTailDot (i j : Fin (s + u)) (hij : Ne i j) :
      (tailDot i j)^2 <= (e : Int)^2 := by
    have hSplit :
        dotProduct (fun k : Fin (s + u) => T (i.castAdd e) (k.castAdd e))
          (fun k : Fin (s + u) => T (j.castAdd e) (k.castAdd e)) = tailDot i j := by
      unfold dotProduct tailDot y z
      exact Fin.sum_univ_add _
    rw [hSplit.symm]
    exact truncated_dot_sq T hTailSign hTailOrth hij
  have hPair (i j : Fin (s + u)) :
      (if i = j then 0 else (coreDot i j + tailDot i j)^2) <=
        2 * (if i = j then 0 else (coreDot i j)^2) + 2 * (e : Int)^2 := by
    by_cases hij : i = j
    next =>
      simp only [ite_eq_left hij, mul_zero, zero_add]
      exact mul_nonneg (by decide) (sq_nonneg _)
    next =>
      simp only [ite_eq_right hij]
      nlinarith [sq_nonneg (coreDot i j - tailDot i j), hTailDot i j hij]
  calc
    _ = Finset.univ.sum (fun i => Finset.univ.sum fun j =>
        if i = j then 0 else (coreDot i j + tailDot i j)^2) := by
      simp only [coreDot, tailDot, add_assoc]
    _ <= Finset.univ.sum (fun i => Finset.univ.sum fun j =>
        2 * (if i = j then 0 else (coreDot i j)^2) + 2 * (e : Int)^2) := by
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hPair i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib, <- Finset.mul_sum, hCoreEnergy,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
      ring

end Completions
