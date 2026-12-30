module

public import NearMiss.Cutoff
public import NearMiss.Family
public import NearMiss.Obstruction
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Linarith

/-! The threshold theorem as one statement, the existence corollary for
Mathlib's real Hadamard matrices, and an example at order eight showing
that the threshold theorem needs the order to be at least twelve. -/
@[expose] public section
namespace NearMiss

open Finset

variable {n : Nat}

/-- Below `16 n`, for `n` at least 12: a unique Hadamard matrix lies within
two entries, the error and the distance take one of two pairs of values,
and every sequence of strictly improving single-entry changes reaches that
matrix in one or two steps, where no single-entry change improves further. -/
theorem threshold {X : Mat n} (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (hp : 0 < gramError X) (he : gramError X < 16 * (n : Int)) :
    Exists fun H : Mat n => And (IsHadamard H)
      (And (forall i j, gramError H <= gramError (Cutoff.flip H i j))
      (And (forall K : Mat n, IsHadamard K -> d X K <= 2 -> K = H)
      (And (Or (And (gramError X = 8 * ((n : Int) - 1)) (And (d X H = 1) (minDist X = 1)))
               (And (gramError X = 16 * ((n : Int) - 2)) (And (d X H = 2) (minDist X = 2))))
      (And (Exists fun i => Exists fun j => gramError (Cutoff.flip X i j) < gramError X)
        (forall i j, gramError (Cutoff.flip X i j) < gramError X ->
          Or (Cutoff.flip X i j = H)
            (And (Exists fun k => Exists fun l =>
                    gramError (Cutoff.flip (Cutoff.flip X i j) k l) <
                      gramError (Cutoff.flip X i j))
              (forall k l, gramError (Cutoff.flip (Cutoff.flip X i j) k l) <
                  gramError (Cutoff.flip X i j) ->
                Cutoff.flip (Cutoff.flip X i j) k l = H))))))) := by
  have sc := Cutoff.sharp_cutoff hx hn h4 hp he
  cases sc.1 with
  | intro H hH =>
    have hH1 : IsHadamard H := hH.1
    have hH2 : d X H <= 2 := hH.2.1
    have uniq : forall K : Mat n, IsHadamard K -> d X K <= 2 -> K = H :=
      fun K hk dk => (hH.2.2 K hk dk).symm
    have hm := minDist_spec X (Exists.intro H hH1)
    have hdm : d X H = minDist X := by
      cases hm.1 with
      | intro K hK =>
        have hle : minDist X <= d X H := hm.2 (Exists.intro H (And.intro hH1 rfl))
        have hK2 : d X K <= 2 := by rw [hK.2]; exact hle.trans hH2
        rw [<- uniq K hK.1 hK2, hK.2]
    have hxE := E_eq_gramError hx
    have hpE : 0 < E X := by rw [hxE]; exact hp
    have heE : E X < 16 * (n : Int) := by rw [hxE]; exact he
    have desc := Cutoff.descent hx hn h4 hpE heE
    have stop : forall i j, gramError H <= gramError (Cutoff.flip H i j) := by
      intro i j
      have h0 : E H = 0 := (Cutoff.zero_iff hH1.1).mpr hH1
      rw [<- E_eq_gramError hH1.1, <- E_eq_gramError (Cutoff.flip_sign hH1.1 i j), h0]
      exact Cutoff.E_nonneg (Cutoff.flip_sign hH1.1 i j)
    refine Exists.intro H (And.intro hH1 (And.intro stop
      (And.intro uniq (And.intro ?_ (And.intro ?_ ?_)))))
    . rcases sc.2 with c | c
      . exact Or.inl (And.intro c.1 (And.intro (hdm.trans c.2) c.2))
      . exact Or.inr (And.intro c.1 (And.intro (hdm.trans c.2) c.2))
    . cases desc.1 with
      | intro i hi =>
        cases hi with
        | intro j hj =>
          refine Exists.intro i (Exists.intro j ?_)
          rw [<- E_eq_gramError (Cutoff.flip_sign hx i j), <- hxE]
          exact hj
    . intro i j hij
      have hy := Cutoff.flip_sign hx i j
      have hij' : E (Cutoff.flip X i j) < E X := by
        rw [E_eq_gramError hy, hxE]
        exact hij
      have d1 : d X (Cutoff.flip X i j) = 1 := Cutoff.dist_flip hx i j
      have step := desc.2 i j hij'
      dsimp only at step
      rcases step with h | h
      . exact Or.inl (uniq _ h (by omega))
      . right
        refine And.intro ?_ ?_
        . cases h.1 with
          | intro k hk =>
            cases hk with
            | intro l hl =>
              refine Exists.intro k (Exists.intro l ?_)
              rw [<- E_eq_gramError (Cutoff.flip_sign hy k l), <- E_eq_gramError hy]
              exact hl
        . intro k l hkl
          have hkl' : E (Cutoff.flip (Cutoff.flip X i j) k l) < E (Cutoff.flip X i j) := by
            rw [E_eq_gramError (Cutoff.flip_sign hy k l), E_eq_gramError hy]
            exact hkl
          apply uniq _ (h.2 k l hkl')
          have t := Cutoff.triangle X (Cutoff.flip X i j) (Cutoff.flip (Cutoff.flip X i j) k l)
          rw [d1, Cutoff.dist_flip hy k l] at t
          omega

/-- An integer Hadamard matrix of positive order is a real Hadamard matrix
in the sense of Mathlib. -/
theorem real_of_int {H : Mat n} (hn : 0 < n) (hh : IsHadamard H) :
    Exists fun A : Matrix (Fin n) (Fin n) Real => A.IsHadamard := by
  let A : Matrix (Fin n) (Fin n) Real := Matrix.of fun i j => (H i j : Real)
  refine Exists.intro A ?_
  apply Matrix.IsHadamard.of_mul_conjTranspose
  case hentry =>
    intro i j
    rcases hh.1 i j with h|h <;> simp [A,h,Unitary.mem_iff]
  case hmul =>
    ext i j
    have he := hh.rowDot_eq i j
    unfold rowDot at he
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_apply,
      Matrix.transpose_apply,A,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Fintype.card_fin]
    have h := congrArg (fun x : Int => (x : Real)) he
    by_cases hij : i = j <;> simpa [hij] using h
  case hcard =>
    apply IsRegular.of_ne_zero
    simp [Nat.ne_of_gt hn]

/-- The sign pattern of a real Hadamard matrix is an integer Hadamard matrix. -/
theorem int_of_real {A : Matrix (Fin n) (Fin n) Real} (hA : A.IsHadamard) :
    Exists fun H : Mat n => IsHadamard H := by
  have hent (i j : Fin n) : Or (A i j = 1) (A i j = -1) := by
    have h := hA.apply_mem i j
    rw [Unitary.mem_iff] at h
    have h1 := h.1
    simp only [star_trivial] at h1
    exact mul_self_eq_one_iff.mp h1
  let H : Mat n := Matrix.of fun i j => if A i j = 1 then 1 else -1
  have hcast (i j : Fin n) : ((H i j : Int) : Real) = A i j := by
    rcases hent i j with h | h
    . simp [H, h]
    . have hne : Not (A i j = 1) := by rw [h]; norm_num
      show (((if A i j = 1 then (1:Int) else -1) : Int) : Real) = A i j
      rw [ite_eq_right hne, h]
      norm_num
  refine Exists.intro H (And.intro ?_ ?_)
  . intro i j
    by_cases h : A i j = 1 <;> simp [H, h]
  . ext i j
    have hm := hA.mul_conjTranspose
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hm
    have hij := congrFun (congrFun hm i) j
    apply (Int.cast_injective : Function.Injective (Int.cast : Int -> Real))
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.card_fin] at hij
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, hcast, hij]
    by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- For every positive order divisible by four, a real Hadamard matrix
exists exactly when some sign matrix has Gram error strictly between 0
and `16 n`. -/
theorem exists_iff (hn : 0 < n) (h4 : Dvd.dvd 4 n) :
    Iff (Exists fun A : Matrix (Fin n) (Fin n) Real => A.IsHadamard)
      (Exists fun X : Mat n =>
        And (IsSign X) (And (0 < gramError X) (gramError X < 16 * (n : Int)))) := by
  constructor
  . intro h
    cases h with
    | intro A hA =>
      cases int_of_real hA with
      | intro H hH =>
        let i : Fin n := Fin.mk 0 hn
        refine Exists.intro (Cutoff.flip H i i) (And.intro (Cutoff.flip_sign hH.1 i i) ?_)
        have hz : E H = 0 := (Cutoff.zero_iff hH.1).mpr hH
        have hf := Cutoff.flip_from_zero hH.1 hz i i
        rw [<- E_eq_gramError (Cutoff.flip_sign hH.1 i i), hf]
        constructor <;> omega
  . intro h
    cases h with
    | intro X hX =>
      by_cases h12 : 12 <= n
      . cases threshold hX.1 h12 h4 hX.2.1 hX.2.2 with
        | intro H hH => exact real_of_int hn hH.1
      . have h48 : Or (n = 4) (n = 8) := by omega
        rcases h48 with e | e
        . subst e
          cases exists_skew_pow 2 with
          | intro K hK => exact real_of_int (by decide) hK.1
        . subst e
          cases exists_skew_pow 3 with
          | intro K hK => exact real_of_int (by decide) hK.1

/-- If a Hadamard matrix lies within two entries of a sign matrix, then two
rows of the sign matrix can be chosen so that all other rows are pairwise
orthogonal: rows with no change are orthogonal by the row bound. -/
theorem two_rows {X Y : Mat n} (hX : IsSign X) (hY : IsHadamard Y) (hn : 0 < n)
    (hd : d X Y <= 2) : Exists fun a : Fin n => Exists fun b : Fin n =>
      forall i j, Ne i j -> Ne i a -> Ne i b -> Ne j a -> Ne j b -> rowDot X i j = 0 := by
  have orth (i j : Fin n) (hij : Ne i j) (hi : k X Y i = 0) (hj : k X Y j = 0) :
      rowDot X i j = 0 := by
    have h := abs_rowDot_le hX hY hij
    rw [hi, hj] at h
    have h0 : |rowDot X i j| <= 0 := by simpa using h
    exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
  by_contra hcon
  have step (a b : Fin n) :
      Exists fun i => And (Ne (k X Y i) 0) (And (Ne i a) (Ne i b)) := by
    by_contra hno
    apply hcon
    refine Exists.intro a (Exists.intro b ?_)
    intro i j hij hia hib hja hjb
    apply orth i j hij
    . by_contra hki
      exact hno (Exists.intro i (And.intro hki (And.intro hia hib)))
    . by_contra hkj
      exact hno (Exists.intro j (And.intro hkj (And.intro hja hjb)))
  let z : Fin n := Fin.mk 0 hn
  cases step z z with
  | intro i1 h1 =>
    cases step i1 i1 with
    | intro i2 h2 =>
      cases step i1 i2 with
      | intro i3 h3 =>
        have hsub : ({i1, i2, i3} : Finset (Fin n)) <= univ := subset_univ _
        have hs : ({i1, i2, i3} : Finset (Fin n)).sum (k X Y) <= univ.sum (k X Y) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => k_nonneg X Y i)
        have n12 : Not (Membership.mem ({i2, i3} : Finset (Fin n)) i1) := by
          simp only [mem_insert, mem_singleton, not_or]
          exact And.intro (fun e => h2.2.1 e.symm) (fun e => h3.2.1 e.symm)
        have n23 : Not (Membership.mem ({i3} : Finset (Fin n)) i2) := by
          simp only [mem_singleton]
          exact fun e => h3.2.2 e.symm
        rw [sum_insert n12, sum_insert n23, sum_singleton] at hs
        have k1 := k_nonneg X Y i1
        have k2 := k_nonneg X Y i2
        have k3 := k_nonneg X Y i3
        have e1 := h1.1
        have e2 := h2.1
        have e3 := h3.1
        have hd' : univ.sum (k X Y) <= 2 := hd
        omega

/-- Sharpness at an order `4 q` with `q` at least 4 and a skew Hadamard
matrix of order `q`: below `16 n` every sign matrix is within two entries
of a Hadamard matrix, while the family member has error `16 n`, distance
`n` from every Hadamard matrix and no improving rectangle reversal. -/
theorem sharp_skew {q : Nat} {K : Mat q} (hq : 4 <= q) (hK : IsSkewHadamard K) :
    And (forall X : Mat (4 * q), IsSign X -> 0 < gramError X ->
          gramError X < 16 * ((4 * q : Nat) : Int) ->
          Exists fun H : Mat (4 * q) => And (IsHadamard H) (d X H <= 2))
        (obstruction (familyX K)) := by
  refine And.intro ?_ (family_obstruction (by omega) hK)
  intro X hx hp he
  cases threshold hx (by omega) (Dvd.intro q rfl) hp he with
  | intro H hH =>
    refine Exists.intro H (And.intro hH.1 ?_)
    rcases hH.2.2.2.1 with c | c
    . rw [c.2.1]; decide
    . rw [c.2.1]

/-- The same at every order `4 * 2 ^ (t + 2)`, that is at every power of two
from 16. -/
theorem sharp_pow (t : Nat) :
    And (forall X : Mat (4 * 2 ^ (t + 2)), IsSign X -> 0 < gramError X ->
          gramError X < 16 * ((4 * 2 ^ (t + 2) : Nat) : Int) ->
          Exists fun H : Mat (4 * 2 ^ (t + 2)) => And (IsHadamard H) (d X H <= 2))
        (Exists fun X : Mat (4 * 2 ^ (t + 2)) => obstruction X) := by
  cases exists_skew_pow (t + 2) with
  | intro K hK =>
    have hq : 4 <= 2 ^ (t + 2) := by
      rw [pow_add]
      have := Nat.one_le_two_pow (n := t)
      omega
    have h := sharp_skew hq hK
    exact And.intro h.1 (Exists.intro _ h.2)

namespace Eight

/-- Rows given by bit masks: bit `j` of the mask of row `i` is set exactly
when the entry in column `j` is -1. -/
def unpack (w : Array Nat) : Mat 8 := Matrix.of fun i j =>
  if (w[i.val]?.getD 0).testBit j.val then -1 else 1

/-- The Sylvester Hadamard matrix of order 8: the entry in row `i` and
column `j` is -1 exactly when `i` and `j` share an odd number of one bits. -/
def H : Mat 8 := unpack #[0, 170, 204, 102, 240, 90, 60, 150]

/-- Negate the entries (0,0), (1,1) and (2,3) of `H`. -/
def X : Mat 8 := Cutoff.flip (Cutoff.flip (Cutoff.flip H 0 0) 1 1) 2 3

/-- The entries of a matrix as a function, for kernel evaluation. -/
def ent (M : Mat 8) : Fin 8 -> Fin 8 -> Int := fun i j => M i j

theorem H_sylvester : forall i j : Fin 8,
    ent H i j = if (Nat.land i.val j.val).testBit 0 = ((Nat.land i.val j.val).testBit 1 ==
      (Nat.land i.val j.val).testBit 2) then -1 else 1 := by
  decide +kernel

theorem sign : IsSign X := by
  have h : forall a b : Fin 8, Or (ent X a b = 1) (ent X a b = -1) := by decide +kernel
  exact h

theorem hadamard : IsHadamard H := by
  have hs : forall a b : Fin 8, Or (ent H a b = 1) (ent H a b = -1) := by decide +kernel
  have hd : forall a b : Fin 8, rowDot H a b = if a = b then 8 else 0 := by decide +kernel
  refine And.intro hs ?_
  ext i j
  rw [<- rowDot_eq_mul, hd i j]
  by_cases h : i = j <;> simp [h]

theorem gramError_eq : gramError X = 120 := by
  decide +kernel

theorem dist : d X H = 3 := by
  decide +kernel

/-- Removing any two rows leaves a pair of rows that are not orthogonal. -/
theorem spread : forall a b : Fin 8, Exists fun i : Fin 8 => Exists fun j : Fin 8 =>
    And (Ne i j) (And (Ne i a) (And (Ne i b) (And (Ne j a) (And (Ne j b)
      (Ne (rowDot X i j) 0))))) := by
  decide +kernel

theorem minDist_eq : minDist X = 3 := by
  have hm := minDist_spec X (Exists.intro H hadamard)
  have hle : minDist X <= 3 := by
    rw [<- dist]
    exact hm.2 (Exists.intro H (And.intro hadamard rfl))
  cases hm.1 with
  | intro K hK =>
    rw [<- hK.2] at hle
    rw [<- hK.2]
    by_contra hne
    have h2 : d X K <= 2 := by omega
    cases two_rows sign hK.1 (by decide) h2 with
    | intro a ha =>
      cases ha with
      | intro b hb =>
        cases spread a b with
        | intro i hi =>
          cases hi with
          | intro j hj =>
            exact hj.2.2.2.2.2 (hb i j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1)

end Eight

/-- At order 8 the threshold theorem fails: a sign matrix with Gram error
120, below `16 * 8 = 128`, is at distance three from the nearest Hadamard
matrix. -/
theorem order_eight :
    And (IsSign Eight.X) (And (gramError Eight.X = 120) (And (minDist Eight.X = 3)
      (And (IsHadamard Eight.H) (d Eight.X Eight.H = 3)))) :=
  And.intro Eight.sign (And.intro Eight.gramError_eq (And.intro Eight.minDist_eq
    (And.intro Eight.hadamard Eight.dist)))

end NearMiss
