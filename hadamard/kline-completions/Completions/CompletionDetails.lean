import Completions.Completion
import Completions.Profile
import Completions.Ascii

namespace Completions

open scoped Completions.Ascii

open Matrix PartialHad

/-- One copy of each half-constant direction for each core block. -/
abbrev ModeIndex (h : Nat) := Sum (Fin h) (Fin h)

variable {h t s u w r e : Nat}

/-- The separate cost of a new row against the prescribed rows, in the
proof of Proposition 4 of the completion paper. -/
theorem separated_row_cost (B : Blocks h t s u) (hw : Sizes B w r e)
    (ht : 3 <= t) (hg : Gap B) {a b : Fin h -> Int}
    (hab : choice a b) (hsep : a = 0 \/ b = 0)
    {y : Fin s -> Int} {z : Fin u -> Int} (hy : IsSignVec y) (hz : IsSignVec z) :
    (w : Int)^2 <= 240 * t * sqn (B.A.mulVec (row B.v B.v' a b y z)) /\
      (t : Int) * sqn (B.A.mulVec (row B.v B.v' a b y z)) <= 8 * (w : Int)^2 := by
  have wdef : (w : Int) = t * h + ((s : Int) + u) := by exact_mod_cast hw.width
  have deficit : (s : Int) + u = 2 * h + (r : Int) := by exact_mod_cast hw.deficit
  have surplus : (r : Int) <= h := by exact_mod_cast hw.rs
  have ht3 : (3 : Int) <= t := by exact_mod_cast ht
  have hth := mul_le_mul_of_nonneg_right ht3 ((Nat.cast_nonneg h : 0 <= (h : Int)))
  have hwidth : (w : Int) <= 2 * ((t : Int) * h) := by linarith
  have hsquare := square_mono ((Nat.cast_nonneg w : 0 <= (w : Int))) hwidth
  have hlow := mul_le_mul_of_nonneg_left
    (separated_lower B hg.1 hg.2 hab hsep hy hz) ((Nat.cast_nonneg t : 0 <= (t : Int)))
  cases
    scaled_cross B hw.width hw.left hw.right hw.lam hw.lam' hab hy hz
  rename_i hup1 hup2
  exact ctor[by nlinarith only [hsquare, hlow], hup1.trans hup2]

/-- The sign columns split the old rows in each block into equal halves.
The two dot values are counted by the sign of the second direction, so
the statement also applies when the dot values coincide. -/
theorem old_new_half_counts (B : Blocks h t s u) (hv : forall j, B.v j = 1)
    (a b : Fin h -> Int) (y : Fin s -> Int) (z : Fin u -> Int) :
    2 * (Finset.univ.filter fun j => B.v' j = 1).card = t /\
    2 * (Finset.univ.filter fun j => B.v' j = -1).card = t /\
    (forall i j, B.v' j = 1 ->
      dotProduct (B.A (i, j)) (row B.v B.v' a b y z) =
        residual B.T B.P a y i + residual B.U B.Q b z i) /\
    (forall i j, B.v' j = -1 ->
      dotProduct (B.A (i, j)) (row B.v B.v' a b y z) =
        residual B.T B.P a y i - residual B.U B.Q b z i) := by
  classical
  have hs : Finset.univ.sum B.v' = 0 := by simpa [dotProduct, hv] using B.ho
  have count (x : Fin t -> Int) (hx : IsSignVec x) (hz : Finset.univ.sum x = 0) :
      2 * (Finset.univ.filter fun j => x j = 1).card = t := by
    have hterm (j : Fin t) : x j = 2 * (if x j = 1 then (1 : Int) else 0) - 1 := by
      rcases hx j with h | h <;> simp [h]
    have hsum := Finset.sum_congr rfl (fun j (_ : j mem Finset.univ) => hterm j)
    rw [hz, Finset.sum_sub_distrib, <- Finset.mul_sum] at hsum
    simp only [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul,
      mul_one, add_zero, Finset.card_univ, Fintype.card_fin] at hsum
    exact_mod_cast (show (2 : Int) * ((Finset.univ.filter fun j => x j = 1).card : Int) = t by omega)
  have hneg : IsSignVec (fun j => -B.v' j) := by
    intro j
    rcases B.hv' j with h | h <;> simp [h]
  have hdot (i : Fin h) (j : Fin t) :
      dotProduct (B.A (i, j)) (row B.v B.v' a b y z) =
        residual B.T B.P a y i + residual B.U B.Q b z i * B.v' j := by
    change B.A.mulVec (row B.v B.v' a b y z) (i, j) = _
    rw [old_new]
    simp [tens, hv]
  refine ctor[count B.v' B.hv' hs, ?_, ?_, ?_]
  next =>
    have hsum : Finset.univ.sum (fun j => -B.v' j) = 0 := by simp [hs]
    simpa only [neg_eq_iff_eq_neg] using count _ hneg hsum
  next =>
    intro i j hj
    simp [hdot, hj]
  next =>
    intro i j hj
    simp [hdot, hj, sub_eq_add_neg]

/-- The tail corner contribution in the proof of Proposition 4. The
coefficient tails are the leading square of a Hadamard matrix of order d+e. -/
theorem truncated_tail_corner {d e : Nat} (H : Matrix (Fin (d + e)) (Fin (d + e)) Int)
    (hs : IsSignMat H) (hr : orth H) (hc : orth H.transpose) :
    let X := H.submatrix (Fin.castAdd e) (Fin.castAdd e)
    let C := H.submatrix (Fin.natAdd d) (Fin.natAdd d)
    energy X = (d : Int) * e * ((d : Int) - e) + energy C := by
  dsimp only
  apply corner_error (B := H.submatrix (Fin.castAdd e) (Fin.natAdd d))
  next =>
    exact fun i j => hs _ _
  next =>
    exact fun i j => hs _ _
  next =>
    intro i j hij
    have hi := hr (i.castAdd e) (j.castAdd e) (fun h => hij (Fin.castAdd_inj.mp h))
    simpa [dotProduct, Fin.sum_univ_add] using hi
  next =>
    intro i j hij
    have hi := hc (i.natAdd d) (j.natAdd d) (fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)))
    simpa [dotProduct, Fin.sum_univ_add] using hi

/-- A row of a truncated Hadamard corner has this many nonorthogonal
partners and has the stated upper and lower costs. -/
theorem corner_partner_bound {n r : Nat}
    (X : Matrix (Fin n) (Fin n) Int)
    (B : Matrix (Fin n) (Fin r) Int) (C : Matrix (Fin r) (Fin r) Int)
    (hb : IsSignMat B) (hc : IsSignMat C)
    (rows : forall i j, Ne i j -> dotProduct (X i) (X j) + dotProduct (B i) (B j) = 0)
    (cols : B.transpose * B + C.transpose * C = ((n : Int) + r) *s (1 : Matrix (Fin r) (Fin r) Int))
    (i : Fin n) :
    let cost := Finset.univ.sum fun j => if i = j then 0 else dotProduct (X i) (X j)^2
    let partners := (Finset.univ.filter fun j => i <> j /\ dotProduct (X i) (X j) <> 0).card
    (n : Int) * r - (r : Int)^3 <= cost /\ cost <= (n : Int) * r /\
      (n : Int) * r - (r : Int)^3 <= (partners : Int) * (r : Int)^2 := by
  classical
  dsimp only
  have hp := corner_profile X B C hb rows cols i
  have hl := corner_row_bound C hc (hb i)
  have hu := sqn_nonneg (C.mulVec (B i))
  have hlo : (n : Int) * r - (r : Int)^3 <=
      Finset.univ.sum (fun j => if i = j then 0 else dotProduct (X i) (X j)^2) := by linarith
  refine ctor[hlo, by linarith, hlo.trans ?_]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  simp only [Nat.cast_one, one_mul]
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  next =>
    simp [hij]
  next =>
    by_cases hz : dotProduct (X i) (X j) = 0
    next =>
      simp [hz, hij]
    next =>
      simpa [hij, hz] using (corner_pair X B hb rows i j hij).2

end Completions
