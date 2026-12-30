import Package.Transfers.Cells
import Young.PatternOps

/-! Adjoint forms of the labelled matrix operations in Young 2612.10047,
Section 2, and Farrell 2612.11821, Section 8. The square norm records the
same support as the real weighing matrices. -/

open Matrix Finset
noncomputable section
namespace Young.SignedOrders
open Eight.Rows.Signed

set_option autoImplicit false

local infixr:73 " .* " => HSMul.hSMul
local postfix:1024 "^H" => Matrix.conjTranspose
local postfix:1024 "^T" => Matrix.transpose

section Pattern
variable {I J L : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [DecidableEq L]

def ComplexPattern (N : Nat) (seen : I -> L -> Prop) : Prop :=
  Exists fun W : Matrix I I Complex => Exists fun lab : I -> L =>
    And (W * W^H = (N : Complex) .* (1 : Matrix I I Complex)) (And
      (forall i j, W i j = 0 \/ W i j ^ 4 = 1)
      (forall i l, (univ.sum fun j => if lab j = l then Complex.normSq (W i j) else 0) =
        @ite Real (seen i l) (Classical.propDecidable _) 1 0))

theorem complexColumnGram {W : Matrix I I Complex} {c : Complex} (hc : Ne c 0)
    (h : W * W^H = c .* (1 : Matrix I I Complex)) : W^H * W = c .* (1 : Matrix I I Complex) := by
  have invLeft : Inv.inv c * c = 1 := by field_simp
  have invRight : c * Inv.inv c = 1 := by field_simp
  have hi : W * (Inv.inv c .* W^H) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, invLeft, one_smul]
  have ho := mul_eq_one_comm.mp hi
  rw [Matrix.smul_mul] at ho
  conv_rhs => rw [<- ho, smul_smul, invRight, one_smul]

theorem complexDirectGram {A : Matrix I I Complex} {B : Matrix J J Complex} {v : Complex}
    (ha : A * A^H = v .* (1 : Matrix I I Complex))
    (hb : B * B^H = v .* (1 : Matrix J J Complex)) :
    fromBlocks A 0 0 B * (fromBlocks A 0 0 B)^H = v .* (1 : Matrix (Sum I J) (Sum I J) Complex) := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, <- fromBlocks_one, fromBlocks_smul]
  simp [ha, hb]

theorem fourthRoot_normSq {z : Complex} (hz : z^4 = 1) : Complex.normSq z = 1 := by
  rcases fourthRoot_cases hz with h|h|h|h <;> norm_num [h, Complex.normSq]

theorem fourthRoot_star {z : Complex} (hz : z^4 = 1) : (star z)^4 = 1 := by
  rw [<- star_pow, hz, star_one]

theorem fourthRoot_neg {z : Complex} (hz : z^4 = 1) : (-z)^4 = 1 := by
  have ev : Even (4 : Nat) := by decide
  rwa [ev.neg_pow]

theorem complexGram_of_real {A : Matrix I I Real} {v : Real} (h : A * A^T = v .* (1 : Matrix I I Real)) :
    A.map Complex.ofReal * (A.map Complex.ofReal)^H = (v : Complex) .* (1 : Matrix I I Complex) := by
  ext i j
  have e := congrArg (fun M : Matrix I I Real => Complex.ofReal (M i j)) h
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, apply_ite] using e

theorem ComplexPattern.ofReal {N : Nat} {seen : I -> L -> Prop} (h : Pattern N seen) :
    ComplexPattern N seen := by
  choose A lab da using h
  refine Exists.intro (A.map Complex.ofReal) (Exists.intro lab (And.intro ?_ (And.intro ?_ ?_)))
  . exact_mod_cast complexGram_of_real da.1
  . intro i j
    rcases da.2.1 i j with h | h
    . left; simp [h]
    . exact Or.inr (realSign_fourthRoot h)
  . intro i l
    simpa [Complex.normSq_ofReal, pow_two] using da.2.2 i l

theorem ComplexPattern.directSum {N : Nat} {f : I -> L -> Prop} {g : J -> L -> Prop}
    (hf : ComplexPattern N f) (hg : ComplexPattern N g) :
    ComplexPattern N (Sum.elim f g) := by
  choose A l da using hf
  choose B m db using hg
  refine Exists.intro (fromBlocks A 0 0 B) (Exists.intro (Sum.elim l m)
    (And.intro (complexDirectGram da.1 db.1) (And.intro ?_ ?_)))
  . rintro (i|i) (j|j) <;> simp [da.2.1, db.2.1]
  . rintro (i|i) a
    . simp [Fintype.sum_sum_type]; exact da.2.2 i a
    . simp [Fintype.sum_sum_type]; exact db.2.2 i a

theorem ComplexPattern.reindex {N : Nat} {f : I -> L -> Prop} (h : ComplexPattern N f)
    (e : Equiv J I) : ComplexPattern N (fun j => f (e j)) := by
  choose A l da using h
  refine Exists.intro (A.submatrix e e) (Exists.intro (fun j => l (e j))
    (And.intro ?_ (And.intro (fun i j => da.2.1 (e i) (e j)) ?_)))
  . rw [conjTranspose_submatrix, submatrix_mul_equiv, da.1, submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]
  . intro i x
    have hi := da.2.2 (e i) x
    rw [<- e.sum_comp (fun j => if l j = x then Complex.normSq (A (e i) j) else 0)] at hi
    exact hi

end Pattern

section Fill
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

private theorem uniqueFourthRoot {X : Type} [Fintype X] {f : X -> Complex}
    (h : forall x, f x = 0 \/ f x ^ 4 = 1) (hs : (univ.sum fun x => Complex.normSq (f x)) = 1) :
    Exists fun x => And (f x ^ 4 = 1) (forall y, Ne y x -> f y = 0) := by
  classical
  choose x hx using exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  have hu := (h x).resolve_left (fun he => hx.2 (by simp [he]))
  refine Exists.intro x (And.intro hu (fun y hy => ?_))
  apply Complex.normSq_eq_zero.mp
  have le := add_le_sum (s := univ) (f := fun x => Complex.normSq (f x))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ y) (mem_univ x) hy
  rw [fourthRoot_normSq hu, hs] at le
  linarith [Complex.normSq_nonneg (f y)]

/-- Row mixing followed by a Hadamard fill in each labelled column class. -/
theorem ComplexPattern.finish {N b : Nat} {seen : Prod I Bool -> L -> Prop} (hn : 0 < N)
    (rows : Fintype.card I = N*b) (pat : ComplexPattern N seen)
    (comp : forall i l, seen (i,true) l <-> Not (seen (i,false) l)) (fill : Quaternary b) :
    Quaternary (2*N*b) := by
  classical
  choose W lab dw using pat
  have g := dw.1
  have hW := dw.2.1
  have hits := dw.2.2
  choose B hb using fill
  choose F hf using quaternaryOfReal H.two
  let bf : Equiv Bool (Fin 2) := Fintype.equivFinOfCardEq (by simp)
  let K := F.submatrix bf bf
  have kg : K * K^H = (2 : Complex) .* (1 : Matrix Bool Bool Complex) := by
    have hk : K.IsHadamard := (isHadamard_submatrix_equiv_iff bf bf).2 hf.1
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using hk.mul_conjTranspose
  have col (j) : (univ.sum fun i => Complex.normSq (W i j)) = (N : Real) := by
    have d := congrArg (fun A : Matrix (Prod I Bool) (Prod I Bool) Complex => (A j j).re)
      (complexColumnGram (by exact_mod_cast hn.ne') g)
    simpa [Matrix.mul_apply, Complex.re_sum, conjTranspose_apply, Complex.star_def,
      <- Complex.normSq_eq_conj_mul_self] using d
  have row (i : I) (l : L) :
      (univ.sum fun a : Bool => univ.sum fun j =>
        if lab j = l then Complex.normSq (W (i,a) j) else 0) = 1 := by
    simp only [hits, Fintype.sum_bool, comp]
    by_cases h : seen (i,false) l <;> simp [h]
  have card (l : L) : Fintype.card {j // lab j = l} = b := by
    have d : (univ.sum fun i => univ.sum fun j =>
        if lab j = l then Complex.normSq (W i j) else 0) = (N : Real)*b := by
      rw [Fintype.sum_prod_type]
      simp only [row, sum_const, card_univ, nsmul_eq_mul, rows, Nat.cast_mul, mul_one]
    rw [sum_comm] at d
    have inner (j) : (univ.sum fun i => if lab j = l then Complex.normSq (W i j) else 0) =
        if lab j = l then (N : Real) else 0 := by
      split_ifs <;> simp [col]
    simp_rw [inner] at d
    rw [<- sum_filter, sum_const, nsmul_eq_mul, mul_comm] at d
    rw [Fintype.card_subtype]
    have d' : N * (univ.filter fun j => lab j = l).card = N * b := by exact_mod_cast d
    exact Nat.eq_of_mul_eq_mul_left hn d'
  let pos (l : L) : Equiv {j // lab j = l} (Fin b) := Fintype.equivFinOfCardEq (card l)
  let e := (Equiv.sigmaEquivProdOfEquiv pos).symm.trans (Equiv.sigmaFiberEquiv lab)
  have eLab (l : L) (k : Fin b) : lab (e (l,k)) = l := ((pos l).symm k).property
  have frow (i : I) (l : L) :
      (univ.sum fun a : Prod Bool (Fin b) => Complex.normSq (W (i,a.1) (e (l,a.2)))) = 1 := by
    rw [Fintype.sum_prod_type, <- row i l]
    apply sum_congr rfl
    intro a _
    rw [<- e.sum_comp (fun j => if lab j = l then Complex.normSq (W (i,a) j) else 0),
      Fintype.sum_prod_type]
    simp [eLab]
  let S := Matrix.kroneckerMap (fun x y => x*y) (1 : Matrix I I Complex) K
  let D0 := Matrix.kroneckerMap (fun x y => x*y) (1 : Matrix L L Complex) B
  let D := D0.submatrix e.symm e.symm
  have sg : S * S^H = (2 : Complex) .* (1 : Matrix (Prod I Bool) (Prod I Bool) Complex) := by
    unfold S
    rw [conjTranspose_kronecker, conjTranspose_one, <- mul_kronecker_mul, one_mul, kg,
      kronecker_smul, one_kronecker_one]
  have dg : D * D^H = (b : Complex) .* (1 : Matrix (Prod I Bool) (Prod I Bool) Complex) := by
    have d0 : D0 * D0^H = (b : Complex) .* (1 : Matrix (Prod L (Fin b)) (Prod L (Fin b)) Complex) := by
      unfold D0
      rw [conjTranspose_kronecker, conjTranspose_one, <- mul_kronecker_mul, one_mul,
        hb.1.mul_conjTranspose, Fintype.card_fin, kronecker_smul, one_kronecker_one]
    rw [conjTranspose_submatrix, submatrix_mul_equiv, d0, submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]
  let T := S * W * D
  have formula (i : I) (a : Bool) (l : L) (k : Fin b) :
      T (i,a) (e (l,k)) = univ.sum fun t : Prod Bool (Fin b) =>
        K a t.1 * W (i,t.1) (e (l,t.2)) * B t.2 k := by
    have sw (j : Prod I Bool) : (S * W) (i,a) j = univ.sum fun u : Bool => K a u * W (i,u) j := by
      simp [S, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul]
    change (S * W * D) (i,a) (e (l,k)) = _
    rw [Matrix.mul_apply, <- e.sum_comp (fun j => (S * W) (i,a) j * D j (e (l,k))),
      Fintype.sum_prod_type]
    simp [D, D0, Matrix.one_apply, mul_ite, Fintype.sum_prod_type, sw, sum_comm, add_mul]
  have entry (i j : Prod I Bool) : T i j ^ 4 = 1 := by
    cases i with
    | mk i a =>
      choose lk hJ using e.surjective j
      subst j
      cases lk with
      | mk l k =>
        choose t ht using uniqueFourthRoot (fun t : Prod Bool (Fin b) => hW (i,t.1) (e (l,t.2)))
          (frow i l)
        rw [formula, sum_eq_single t]
        . simp [mul_pow, K, hf.2, ht.1, hb.2]
        . intro x _ hx
          rw [ht.2 x hx, mul_zero, zero_mul]
        . simp
  have size : Fintype.card (Prod I Bool) = 2*N*b := by simp [rows]; ring
  have gram : T * T^H = (Fintype.card (Prod I Bool) : Complex) .*
      (1 : Matrix (Prod I Bool) (Prod I Bool) Complex) := by
    calc
      T * T^H = S * (W * (D*D^H) * W^H) * S^H := by
        simp only [T, conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        simp only [dg, Matrix.mul_smul, Matrix.smul_mul, mul_one, g, sg, smul_smul, size]
        congr 1
        push_cast
        ring
  let fin : Equiv (Prod I Bool) (Fin (2*N*b)) := Fintype.equivFinOfCardEq size
  have hT : T.IsHadamard := by
    by_cases h0 : Fintype.card (Prod I Bool) = 0
    . have inst := Fintype.card_eq_zero_iff.mp h0
      exact IsHadamard.mk (fun i => isEmptyElim i) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    exact IsHadamard.of_mul_conjTranspose (fun i j => fourthRoot_unit (entry i j)) gram
      (IsRegular.of_ne_zero (by exact_mod_cast h0))
  exact Exists.intro _ (And.intro (hT.reindex fin fin) (fun i j => entry (fin.symm i) (fin.symm j)))

end Fill
end Young.SignedOrders
