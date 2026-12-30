import Obstructions.Basic

/-! Farrell, 2612.09452v1, Theorem 7.3. -/

namespace Obstructions

variable {s n : Nat}

private def blocks (V : ZMod n -> Matrix (Fin s) (Fin s) Int) :
    Matrix (Prod (ZMod n) (Fin s)) (Prod (ZMod n) (Fin s)) Int :=
  Matrix.of fun p q => V (q.1 - p.1) p.2 q.2

/-- Block (i,j) of the row Gram matrix is the correlation at lag j - i.
In the sum over block columns k, put t = k - j. -/
private theorem blocks_gram [NeZero n] (V : ZMod n -> Matrix (Fin s) (Fin s) Int)
    (gram : forall d : ZMod n,
      Finset.univ.sum (fun t => V (t + d) * (V t).transpose) =
        if d = 0 then (n : Matrix (Fin s) (Fin s) Int) else 0) :
    blocks V * (blocks V).transpose = (n : Matrix _ _ Int) := by
  refine Matrix.ext fun (i, a) (j, b) => ?_
  calc
    _ = (Finset.univ.sum (fun t => V (t + (j - i)) * (V t).transpose)) a b := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
      apply Fintype.sum_equiv (Equiv.subRight j)
      intro k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, blocks, Matrix.of_apply,
        Equiv.subRight_apply, sub_add_sub_cancel]
    _ = _ := by
      rw [gram]
      by_cases h : j = i
      . subst j
        simp [Matrix.natCast_apply]
      . simp [Matrix.natCast_apply, sub_ne_zero.mpr h, Ne.symm h]

/-- Modulo two the transpose is a right inverse. The vector space is finite. -/
private theorem injective_mod_two {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I Int) (ho : Odd n) (gram : M * M.transpose = (n : Matrix I I Int)) :
    Function.Injective (M.map (Int.castRingHom (ZMod 2))).mulVec := by
  let f := (Int.castRingHom (ZMod 2)).mapMatrix (m := I)
  have h : f M * f M.transpose = 1 := by
    rw [<- map_mul, gram, map_natCast]
    ext i j
    simp [Matrix.natCast_apply, Matrix.one_apply, ho.natCast_zmod_two]
  change Function.Injective (f M).mulVec
  apply Finite.injective_iff_surjective.mpr
  intro x
  refine Exists.intro ((f M.transpose).mulVec x) ?_
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- Farrell, 2612.09452v1, Theorem 7.3. A square multiplier of odd length
greater than one cannot satisfy the cyclic Gram identities. The natural
number cast to a matrix denotes that multiple of the identity. -/
theorem square_obstruction (hs : 0 < s) (hn : 1 < n) (ho : Odd n)
    (V : ZMod n -> Matrix (Fin s) (Fin s) Int)
    (row : forall t i, exists j, (V t i j = 1 \/ V t i j = -1) /\
      forall k, Ne k j -> V t i k = 0) :
    letI : NeZero n := NeZero.mk (by omega)
    Not (forall d : ZMod n,
      Finset.univ.sum (fun t => V (t + d) * (V t).transpose) =
        if d = 0 then (n : Matrix (Fin s) (Fin s) Int) else 0) := by
  let _ : NeZero n := NeZero.mk (by omega)
  intro gram
  let M := (blocks V).map (Int.castRingHom (ZMod 2))
  have inj : Function.Injective M.mulVec :=
    injective_mod_two (blocks V) ho (blocks_gram V gram)
  -- All block column indicators have the same image.
  let v (j : ZMod n) (p : Prod (ZMod n) (Fin s)) : ZMod 2 := if p.1 = j then 1 else 0
  have image (j : ZMod n) : M.mulVec (v j) = fun _ => 1 := by
    funext p
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, M, blocks, v, mul_ite,
      Finset.sum_ite_irrel]
    cases row (j - p.1) p.2 with
    | intro a ha =>
      rw [Finset.sum_eq_single a]
      . rcases ha.1 with h | h <;> simp [h]
      . intro b _ hb
        simp [ha.2 b hb]
      . simp
  let _ : Fact (1 < n) := Fact.mk hn
  have eq := inj ((image 0).trans (image 1).symm)
  have h := congrFun eq (0, Fin.mk 0 hs)
  simp [v] at h

end Obstructions
