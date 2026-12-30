import Completions.CompletionDetails
import Completions.Ascii

namespace Completions

open scoped Completions.Ascii

open Matrix PartialHad

/-- The original row index for each core after repeating rows. -/
def repeatedKey {I R : Type} (f : R embeds I) : Sum I R -> I := Sum.elim id f

/-- Precisely two ordered pairs contribute for each repeated core. -/
theorem repeated_pair_count {I R : Type} [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] (f : R embeds I) :
    (Finset.univ.filter fun p : (Sum I R) >< (Sum I R) =>
      p.1 <> p.2 /\ repeatedKey f p.1 = repeatedKey f p.2).card = 2 * Fintype.card R := by
  classical
  let pairs := {p : (Sum I R) >< (Sum I R) //
    p.1 <> p.2 /\ repeatedKey f p.1 = repeatedKey f p.2}
  let encode : Sum R R -> pairs := fun p => p.elim
    (fun r => ctor[(Sum.inl (f r), Sum.inr r), by simp [repeatedKey, Sum.elim]])
    (fun r => ctor[(Sum.inr r, Sum.inl (f r)), by simp [repeatedKey, Sum.elim]])
  have hinj : Function.Injective encode := by
    intro i j hij
    have e := congrArg Subtype.val hij
    cases i <;> cases j <;> simpa [encode, Sum.elim] using e
  have hsurj : Function.Surjective encode := by
    intro p
    cases p
    rename_i ij hp
    cases ij
    rename_i i j
    cases hp
    rename_i hn he
    cases i <;> cases j
    next i j =>
      exact False.elim (hn (congrArg Sum.inl he))
    next i j =>
      change i = f j at he
      subst i
      exact ctor[Sum.inl j, rfl]
    next i j =>
      change f i = j at he
      subst j
      exact ctor[Sum.inr i, rfl]
    next i j =>
      exact False.elim (hn (congrArg Sum.inr (f.injective he)))
  have hcard := Fintype.card_congr (Equiv.ofBijective encode ctor[hinj, hsurj])
  simpa [pairs, Fintype.card_subtype, two_mul] using hcard.symm

/-- Each repeated pair has squared contribution (L+c)^2. Every other
distinct pair has squared contribution c^2. Here c is its tail dot. -/
theorem repeated_pair_contribution {I R J K : Type} [DecidableEq I]
    [Fintype J] [Fintype K] (f : R embeds I)
    (C : Matrix I J Int) (T : Matrix (Sum I R) K Int) (L : Int)
    (hC : forall i j, dotProduct (C i) (C j) = if i = j then L else 0)
    (i j : Sum I R) :
    let Z (i : Sum I R) : Sum J K -> Int := Sum.elim (C (repeatedKey f i)) (T i)
    let c := dotProduct (T i) (T j)
    (dotProduct (Z i) (Z j))^2 =
      if repeatedKey f i = repeatedKey f j then (L+c)^2 else c^2 := by
  dsimp only
  have he : dotProduct (Sum.elim (C (repeatedKey f i)) (T i))
      (Sum.elim (C (repeatedKey f j)) (T j)) =
      dotProduct (C (repeatedKey f i)) (C (repeatedKey f j)) + dotProduct (T i) (T j) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [he, hC]
  split <;> simp

private def firstCoeff {h : Nat} (x : ModeIndex h -> Int) (i : Fin h) : Int :=
  if x (.inl i) = x (.inr i) then x (.inl i) else 0

private def secondCoeff {h : Nat} (x : ModeIndex h -> Int) (i : Fin h) : Int :=
  if x (.inl i) = x (.inr i) then 0 else x (.inl i)

private theorem coefficients_from_halves {h : Nat} (x : ModeIndex h -> Int)
    (hx : IsSignVec x) (i : Fin h) :
    firstCoeff x i + secondCoeff x i = x (.inl i) /\
      firstCoeff x i - secondCoeff x i = x (.inr i) /\
      ((firstCoeff x i = 0 /\ (secondCoeff x i = 1 \/ secondCoeff x i = -1)) \/
        (secondCoeff x i = 0 /\ (firstCoeff x i = 1 \/ firstCoeff x i = -1))) := by
  rcases hx (.inl i) with h1 | h1 <;> rcases hx (.inr i) with h2 | h2 <;>
    simp [firstCoeff, secondCoeff, h1, h2]

/-- The core obtained by specifying one sign for each half of each block. -/
def mixedCore {h t s u : Nat} (B : Blocks h t s u) (x : ModeIndex h -> Int) :
    Core h t -> Int := tens (firstCoeff x) B.v + tens (secondCoeff x) B.v'

/-- The sign assigned to each half of a Kline block is realized by the
two coefficients from the sum and difference of those signs. -/
theorem mixed_core_halves {h t s u : Nat} (B : Blocks h t s u)
    (hv : forall j, B.v j = 1) (x : ModeIndex h -> Int) (hx : IsSignVec x)
    (i : Fin h) (j : Fin t) :
    mixedCore B x (i, j) = if B.v' j = 1 then x (.inl i) else x (.inr i) := by
  cases coefficients_from_halves x hx i
  rename_i hplus rest
  cases rest
  rename_i hminus rest90
  simp only [mixedCore, Pi.add_apply, tens, hv, mul_one]
  rcases B.hv' j with he | he
  next =>
    simpa [he] using hplus
  next =>
    simpa [he, sub_eq_add_neg] using hminus

private theorem half_core_dot {h t s u : Nat} (B : Blocks h t s u)
    (x y : ModeIndex h -> Int) (hx : IsSignVec x) (hy : IsSignVec y) :
    2 * dotProduct (mixedCore B x) (mixedCore B y) = (t : Int) * dotProduct x y := by
  rw [mixedCore, mixedCore, core_dot B.hv B.hv' B.ho]
  simp only [dotProduct, Fintype.sum_sum_type, <- Finset.sum_add_distrib]
  have hsum :
      (Finset.univ.sum fun k => x (.inl k) * y (.inl k) + x (.inr k) * y (.inr k)) =
        2 * (Finset.univ.sum fun k =>
          firstCoeff x k * firstCoeff y k + secondCoeff x k * secondCoeff y k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [<- (coefficients_from_halves x hx k).1, <- (coefficients_from_halves x hx k).2.1,
      <- (coefficients_from_halves y hy k).1, <- (coefficients_from_halves y hy k).2.1]
    ring
  rw [hsum]
  ring

/-- The Parseval sum for each surplus pattern in Section 3, for arbitrary
column permutation and a chosen set of distinct rows. -/
theorem permuted_patterns_parseval {h t s u r : Nat} (B : Blocks h t s u)
    (H : Matrix (ModeIndex h) (ModeIndex h) Int) (hs : IsSignMat H)
    (hc : H.transpose * H = (2 * (h : Int)) *s (1 : Matrix (ModeIndex h) (ModeIndex h) Int))
    (perm : Equiv.Perm (ModeIndex h)) (pick : Fin r embeds ModeIndex h) (i : Fin r) :
    (Finset.univ.sum fun j =>
      dotProduct (mixedCore B (H j)) (mixedCore B (fun k => H (pick i) (perm k)))^2) =
      ((t : Int) * h)^2 := by
  let y : ModeIndex h -> Int := fun k => H (pick i) (perm k)
  have hy : IsSignVec y := fun k => hs _ _
  have hnorm : sqn y = 2 * (h : Int) := by
    simpa [sqn, Fintype.card_sum, two_mul] using (dot_self_sign hy)
  have hsum : (Finset.univ.sum fun j => (dotProduct (H j) y)^2) = (2 * (h : Int))^2 := by
    have hh : sqn (H.mulVec y) = (2 * (h : Int))^2 := by
      rw [sqn, Matrix.dotProduct_mulVec, <- Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hc, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul,
        show dotProduct y y = 2 * (h : Int) from hnorm]
      ring
    simpa only [sqn, dotProduct, Matrix.mulVec, pow_two] using hh
  have hdot (j : ModeIndex h) :
      4 * (dotProduct (mixedCore B (H j)) (mixedCore B y))^2 =
        (t : Int)^2 * (dotProduct (H j) y)^2 := by
    have hv := congrArg (fun x : Int => x^2) (half_core_dot B (H j) y (hs j) hy)
    simpa [mul_pow] using hv
  have hx := Finset.sum_congr rfl (fun j (_ : j mem Finset.univ) => hdot j)
  rw [<- Finset.mul_sum, <- Finset.mul_sum, hsum] at hx
  change (Finset.univ.sum fun j => dotProduct (mixedCore B (H j)) (mixedCore B y)^2) = _
  linarith only [hx]

/-- A normalized all-ones row keeps its full dot with the original row
under any column permutation. -/
theorem permuted_all_ones_dot {h t s u : Nat} (B : Blocks h t s u)
    (perm : Equiv.Perm (ModeIndex h)) (x : ModeIndex h -> Int) (hx : forall i, x i = 1) :
    dotProduct (mixedCore B x) (mixedCore B (x comp perm)) = (t : Int) * h := by
  have hdot : dotProduct x (x comp perm) = 2 * (h : Int) := by
    simp [dotProduct, hx, Fintype.card_sum, two_mul]
  have he := half_core_dot B x (x comp perm) (fun k => Or.inl (hx k)) (fun k => Or.inl (hx _))
  rw [hdot] at he
  linarith

/-- The ordered core error for a full bank followed by distinct rows of a
column-permuted bank. The cross terms are the only ones that contribute. -/
theorem permuted_core_energy {h t s u r : Nat} (B : Blocks h t s u)
    (H : Matrix (ModeIndex h) (ModeIndex h) Int) (hs : IsSignMat H) (ho : orth H)
    (hc : H.transpose * H = (2 * (h : Int)) *s (1 : Matrix (ModeIndex h) (ModeIndex h) Int))
    (perm : Equiv.Perm (ModeIndex h)) (pick : Fin r embeds ModeIndex h) :
    energy (stack (fun i => mixedCore B (H i))
      (fun i => mixedCore B (fun k => H (pick i) (perm k)))) = 2 * (r : Int) * ((t : Int) * h)^2 := by
  let X : Matrix (ModeIndex h) (Core h t) Int := fun i => mixedCore B (H i)
  let Y : Matrix (Fin r) (Core h t) Int := fun i => mixedCore B (fun k => H (pick i) (perm k))
  have hx : orth X := by
    intro i j hij
    have he := half_core_dot B (H i) (H j) (hs i) (hs j)
    change 2 * dotProduct (X i) (X j) = _ at he
    rw [ho i j hij, mul_zero] at he
    linarith
  have hy : orth Y := by
    intro i j hij
    have he := half_core_dot B (fun k => H (pick i) (perm k)) (fun k => H (pick j) (perm k))
      (fun k => hs _ _) (fun k => hs _ _)
    change 2 * dotProduct (Y i) (Y j) = _ at he
    have he' : dotProduct (fun k => H (pick i) (perm k)) (fun k => H (pick j) (perm k)) = 0 :=
      (Equiv.sum_comp perm (fun k => H (pick i) k * H (pick j) k)).trans (ho _ _ (pick.injective.ne hij))
    rw [he', mul_zero] at he
    linarith
  change energy (stack X Y) = _
  rw [stack_energy hx, energy_orth hy, add_zero]
  have hh (i : Fin r) : sqn (X.mulVec (Y i)) = ((t : Int) * h)^2 := by
    simpa only [sqn, pow_two, dotProduct, Matrix.mulVec] using
      permuted_patterns_parseval B H hs hc perm pick i
  simp [hh, mul_assoc]

private theorem energy_row_equiv {I I' J : Type} [Fintype I] [Fintype I'] [Fintype J]
    [DecidableEq I] [DecidableEq I'] (X : Matrix I J Int) (e : I' equiv I) :
    energy (X.submatrix e id) = energy X := by
  let f (i j : I) := if i = j then 0 else dotProduct (X i) (X j)^2
  have hf (i j : I') :
      (if i = j then 0 else dotProduct (X.submatrix e id i) (X.submatrix e id j)^2) =
      f (e i) (e j) := by
    have hrow (i : I') : X.submatrix e id i = X (e i) := by funext j; rfl
    simp [f, hrow]
  unfold energy
  simp_rw [hf, fun i => Equiv.sum_comp e (f (e i))]
  exact Equiv.sum_comp e (fun i => Finset.univ.sum (f i))

/-- The same upper bound holds for the mixed construction with any column
permutation and any choice of distinct surplus rows. The prescribed
rows are retained and the new cores have the specified patterns. -/
theorem permuted_completion_upper {h t s u w r e : Nat} (B : Blocks h t s u)
    (hw : Sizes B w r e) (H : Matrix (ModeIndex h) (ModeIndex h) Int)
    (hs : IsSignMat H) (ho : orth H) (hc : H.transpose * H = (2 * (h : Int)) *s (1 : Matrix (ModeIndex h) (ModeIndex h) Int))
    (perm : Equiv.Perm (ModeIndex h)) (pick : Fin r embeds ModeIndex h)
    (ht : Young.H (s + u + e)) :
    Exists fun Z : Extra h t s u => IsSignMat (stack B.A Z) /\
      (t : Int)^2 * energy (stack B.A Z) <= 44 * (w : Int)^3 /\
      Exists fun rowEquiv : Equiv (Fin (s + u)) (Sum (ModeIndex h) (Fin r)) => forall i k,
        Z i (.inl k) =
          stack (fun j => mixedCore B (H j))
            (fun j => mixedCore B (fun l => H (pick j) (perm l))) (rowEquiv i) k := by
  cases int_hadamard ht
  rename_i T rest
  cases rest
  rename_i hT rest
  cases rest
  rename_i hTo rest213
  let rowEquiv : Fin (s + u) equiv Sum (ModeIndex h) (Fin r) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum, hw.deficit, two_mul])
  let pat (i : Fin (s + u)) : ModeIndex h -> Int :=
    (rowEquiv i).elim H (fun j k => H (pick j) (perm k))
  let a (i : Fin (s + u)) := firstCoeff (pat i)
  let b (i : Fin (s + u)) := secondCoeff (pat i)
  let y (i : Fin (s + u)) (j : Fin s) := T (i.castAdd e) ((j.castAdd u).castAdd e)
  let z (i : Fin (s + u)) (j : Fin u) := T (i.castAdd e) ((j.natAdd s).castAdd e)
  let Z : Extra h t s u := fun i => row B.v B.v' (a i) (b i) (y i) (z i)
  let C : Matrix (Fin (s + u)) (Core h t) Int := fun i => mixedCore B (pat i)
  let Tc : Matrix (Fin (s + u)) (Fin (s + u)) Int := T.submatrix (Fin.castAdd e) (Fin.castAdd e)
  let Td : Matrix (Fin (s + u)) (Fin e) Int := T.submatrix (Fin.castAdd e) (Fin.natAdd (s + u))
  have hpat (i : Fin (s + u)) : IsSignVec (pat i) := by
    intro j
    dsimp [pat]
    cases rowEquiv i <;> exact hs _ _
  have hab (i : Fin (s + u)) : choice (a i) (b i) :=
    fun j => (coefficients_from_halves (pat i) (hpat i) j).2.2
  have hy (i : Fin (s + u)) : IsSignVec (y i) := fun j => hT _ _
  have hz (i : Fin (s + u)) : IsSignVec (z i) := fun j => hT _ _
  have hCoreRow (i : Fin (s + u)) (k : Core h t) :
      C i k = stack (fun j => mixedCore B (H j))
        (fun j => mixedCore B (fun l => H (pick j) (perm l))) (rowEquiv i) k := by
    cases hi : rowEquiv i <;> simp [C, pat, hi, stack, Sum.elim]
  have hC : energy C = 2 * (r : Int) * ((t : Int) * h)^2 := by
    have he : C = (stack (fun j => mixedCore B (H j))
        (fun j => mixedCore B (fun l => H (pick j) (perm l)))).submatrix rowEquiv id := by
      ext i k
      exact hCoreRow i k
    rw [he, energy_row_equiv, permuted_core_energy B H hs ho hc]
  have htail (i j : Fin (s + u)) (hij : i <> j) :
      dotProduct (Tc i) (Tc j)^2 <= (e : Int)^2 := by
    apply (corner_pair Tc Td (fun i j => hT _ _) ?_ i j hij).2
    intro p q hpq
    have he := hTo (p.castAdd e) (q.castAdd e) (fun h => hpq (Fin.castAdd_inj.mp h))
    simpa [dotProduct, Fin.sum_univ_add, Tc, Td] using he
  have hzdot (i j : Fin (s + u)) :
      dotProduct (Z i) (Z j) = dotProduct (C i) (C j) + dotProduct (Tc i) (Tc j) := by
    have he : dotProduct (Tc i) (Tc j) = dotProduct (y i) (y j) + dotProduct (z i) (z j) :=
      Fin.sum_univ_add _
    rw [he]
    change dotProduct (row B.v B.v' (a i) (b i) (y i) (z i)) _ = _
    rw [row_dot B.hv B.hv' B.ho]
    change _ = dotProduct (tens (a i) B.v + tens (b i) B.v')
      (tens (a j) B.v + tens (b j) B.v') + _
    rw [core_dot B.hv B.hv' B.ho]
    ring
  have hnew : energy Z <=
      2 * energy C + 2 * ((s : Int) + u)^2 * (e : Int)^2 := by
    have hi (i j : Fin (s + u)) :
        (if i = j then 0 else dotProduct (Z i) (Z j)^2) <=
          2 * (if i = j then 0 else dotProduct (C i) (C j)^2) + 2 * (e : Int)^2 := by
      by_cases hij : i = j
      next =>
        simp only [hij, ite_true, mul_zero, zero_add]
        positivity
      next =>
        simp only [hij, ite_false, hzdot]
        nlinarith only [sq_nonneg (dotProduct (C i) (C j) - dotProduct (Tc i) (Tc j)), htail i j hij]
    have hsum := Finset.sum_le_sum (fun i (_ : i mem Finset.univ) =>
      Finset.sum_le_sum (fun j (_ : j mem Finset.univ) => hi i j))
    simp only [Finset.sum_add_distrib, <- Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add] at hsum
    unfold energy
    convert hsum using 1 <;> ring
  refine ctor[Z, stack_sign B.sign (fun i => row_sign B.hv B.hv' (hab i) (hy i) (hz i)), ?_, rowEquiv, ?_]
  next =>
    apply total_upper B hw Z
    next =>
      intro i
      have hp := scaled_cross B hw.width hw.left hw.right hw.lam hw.lam' (hab i) (hy i) (hz i)
      exact hp.1.trans hp.2
    next =>
      rw [hC] at hnew
      linarith
  next =>
    intro i k
    exact hCoreRow i k

end Completions
