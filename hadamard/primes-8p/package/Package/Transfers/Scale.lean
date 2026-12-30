import Package.Transfers.Pattern
import Young.PrimeFill

/-! The transfer of Farrell 2612.11821, Section 8, equation (8), with the
adjoint in place of the transpose. The label and row patterns are the same
as for the real matrices. -/

open Matrix Finset

noncomputable section
namespace Young.SignedOrders
open Eight.Rows.Signed Young.Aux Young.PrimeSmall

set_option autoImplicit false

local infixr:73 " .* " => HSMul.hSMul
local postfix:1024 "^H" => Matrix.conjTranspose

private theorem complexBlockGram {I : Type} [Fintype I] [DecidableEq I]
    {U V : Matrix I I Complex} {a b : Complex} (ha : Ne a 0) (hb : Ne b 0)
    (hu : U * U^H = a .* (1 : Matrix I I Complex)) (hv : V * V^H = b .* (1 : Matrix I I Complex)) (comm : U*V = V*U) :
    let Z := fromBlocks U V V^H (-U^H)
    Z * Z^H = (a+b) .* (1 : Matrix (Sum I I) (Sum I I) Complex) := by
  have hc : V^H * U^H = U^H * V^H := by rw [<- conjTranspose_mul, comm, conjTranspose_mul]
  simp only [fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_conjTranspose,
    fromBlocks_multiply, mul_neg, neg_mul, neg_neg, hu, hv, complexColumnGram ha hu,
    complexColumnGram hb hv, comm, hc, add_neg_cancel, <- add_smul]
  rw [add_comm b a, <- fromBlocks_one, fromBlocks_smul, smul_zero]

private def innerIndex (a s : Nat) : Equiv (Side a s) (Prod (Prod (Fin s) (Fin a)) (Fin s)) where
  toFun x := ((x.2.1,x.1),x.2.2)
  invFun x := (x.1.2,x.1.1,x.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem complexSmallPattern {a s : Nat} (ha : 0 < a) (hs : 0 < s)
    (seed : Quaternary (s*a)) (walsh : Quaternary s) :
    ComplexPattern (s*(a+1)) (primeSmallSeen (a := a) (s := s)) := by
  classical
  have : NeZero s := NeZero.mk hs.ne'
  choose A hA using seed
  choose B hB using walsh
  let L := A.submatrix (finProdFinEquiv (m := s) (n := a)) finProdFinEquiv
  let U := Matrix.kroneckerMap (fun x y => x*y) L (1 : Matrix (Fin s) (Fin s) Complex)
  let V := Matrix.kroneckerMap (fun x y => x*y)
    (1 : Matrix (Prod (Fin s) (Fin a)) (Prod (Fin s) (Fin a)) Complex) B
  let f := Equiv.sumProdDistrib (Fin a) (Fin a) (Prod (Fin s) (Fin s))
  let e := f.trans ((innerIndex a s).sumCongr (innerIndex a s))
  let Z := fromBlocks U V V^H (-U^H)
  have lg : L * L^H = ((s*a : Nat) : Complex) .*
      (1 : Matrix (Prod (Fin s) (Fin a)) (Prod (Fin s) (Fin a)) Complex) := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hA.1.mul_conjTranspose, Fintype.card_fin,
      submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]
  have ug : U * U^H = ((s*a : Nat) : Complex) .*
      (1 : Matrix (Prod (Prod (Fin s) (Fin a)) (Fin s)) (Prod (Prod (Fin s) (Fin a)) (Fin s)) Complex) := by
    unfold U
    rw [conjTranspose_kronecker, conjTranspose_one, <- mul_kronecker_mul, mul_one,
      lg, smul_kronecker, one_kronecker_one]
  have vg : V * V^H = (s : Complex) .*
      (1 : Matrix (Prod (Prod (Fin s) (Fin a)) (Fin s)) (Prod (Prod (Fin s) (Fin a)) (Fin s)) Complex) := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one, <- mul_kronecker_mul, one_mul,
      hB.1.mul_conjTranspose, Fintype.card_fin, kronecker_smul, one_kronecker_one]
  have comm : U*V = V*U := by simp [U, V, <- mul_kronecker_mul]
  have uEntry (i j) : U i j = 0 \/ U i j ^ 4 = 1 := by
    by_cases h : i.2 = j.2
    . right; simpa [U, L, Matrix.one_apply, h] using hA.2 (finProdFinEquiv i.1) (finProdFinEquiv j.1)
    . left; simp [U, h]
  have vEntry (i j) : V i j = 0 \/ V i j ^ 4 = 1 := by
    by_cases h : i.1 = j.1
    . right; simpa [V, Matrix.one_apply, h] using hB.2 i.2 j.2
    . left; simp [V, h]
  refine Exists.intro (Z.submatrix e e) (Exists.intro label (And.intro ?_ (And.intro ?_ ?_)))
  . have g := complexBlockGram (by exact_mod_cast (Nat.mul_pos hs ha).ne')
      (by exact_mod_cast hs.ne') ug vg comm
    rw [conjTranspose_submatrix, submatrix_mul_equiv, g, submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]
    congr 1
    push_cast
    ring
  . intro i j
    change Z (e i) (e j) = 0 \/ Z (e i) (e j) ^ 4 = 1
    cases e i with
    | inl i =>
      cases e j with
      | inl j => exact uEntry i j
      | inr j => exact vEntry i j
    | inr i =>
      cases e j with
      | inl j =>
        exact (vEntry j i).imp (by intro h; simp [Z, h]) fourthRoot_star
      | inr j =>
        exact (uEntry j i).imp (by intro h; simp [Z, h]) (fun h => fourthRoot_neg (fourthRoot_star h))
  . have pL (i j) : L i j ^ 4 = 1 := hA.2 _ _
    have up (i j : Prod (Prod (Fin s) (Fin a)) (Fin s)) :
        Complex.normSq (U i j) = if i.2 = j.2 then 1 else 0 := by
      by_cases h : i.2 = j.2 <;> simp [U, Matrix.one_apply, h, fourthRoot_normSq (pL _ _)]
    have vp (i j : Prod (Prod (Fin s) (Fin a)) (Fin s)) :
        Complex.normSq (V i j) = if i.1 = j.1 then 1 else 0 := by
      by_cases h : i.1 = j.1 <;> simp [V, Matrix.one_apply, h, fourthRoot_normSq (hB.2 _ _)]
    have ll (i j) : Complex.normSq (Z (.inl i) (.inl j)) = if i.2 = j.2 then 1 else 0 := up i j
    have lr (i j) : Complex.normSq (Z (.inl i) (.inr j)) = if i.1 = j.1 then 1 else 0 := vp i j
    have rl (i j) : Complex.normSq (Z (.inr i) (.inl j)) = if j.1 = i.1 then 1 else 0 := by
      change Complex.normSq (star (V j i)) = _
      simpa only [Complex.star_def, Complex.normSq_conj] using vp j i
    have rr (i j) : Complex.normSq (Z (.inr i) (.inr j)) = if j.2 = i.2 then 1 else 0 := by
      change Complex.normSq (-star (U j i)) = _
      simpa only [Complex.normSq_neg, Complex.star_def, Complex.normSq_conj] using up j i
    intro r l
    rw [<- f.symm.sum_comp]
    cases r with
    | mk side gi =>
      cases gi with
      | mk g i =>
        cases l with
        | mk base y =>
          rcases side with z|z <;> rcases base with (x|x)|b <;>
            simp only [f, e, Fintype.sum_sum_type, submatrix_apply, Equiv.trans_apply,
              Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
              Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
              Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, innerIndex, Equiv.coe_fn_mk,
              label, primeSmallSeen, ll, lr, rl, rr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
              reduceCtorEq, false_and]
          . simpa using fullSum (fun _ _ => (1 : Real)) (by simp) i x y
          . refine Eq.trans ?_ (ownSum (fun _ => (1 : Real)) (by simp) z g x y)
            simp only [ite_eq_right not_false, Finset.sum_const_zero, zero_add]
            apply sum_congr rfl
            intro t _
            split_ifs <;> simp_all
          . simp
          . refine Eq.trans ?_ (ownSum (fun _ => (1 : Real)) (by simp) z g x y)
            simp only [ite_eq_right not_false, Finset.sum_const_zero, add_zero]
            apply sum_congr rfl
            intro t _
            by_cases hz : z = t.1 <;> by_cases hg : g = t.2.1 <;>
              simp [hz, hg, show (t.1 = z) <-> (z = t.1) from eq_comm,
                show (t.2.1 = g) <-> (g = t.2.1) from eq_comm]
          . simpa [eq_comm] using fullSum (fun _ _ => (1 : Real)) (by simp) i x y
          . simp

/-- The quaternary transfer at scales one and two. -/
theorem scaleTransfer {p s : Nat} (hp : p.Prime) (ho : Odd p) (scale : s = 1 \/ s = 2)
    (h : Quaternary (s*(p-1))) : Quaternary (4*s^2*p) := by
  have hw : H s := by rcases scale with rfl | rfl; exact H.one; exact H.two
  have hs : 0 < s := by omega
  let a := p-1
  have ha : 0 < a := by have := hp.two_le; omega
  have ap : a+1 = p := by have := hp.two_le; omega
  have large := ComplexPattern.ofReal (primeLargePattern ha hs (by rwa [ap]) (by rwa [ap]) hw)
  have small := complexSmallPattern ha hs h (quaternaryOfReal hw)
  let pat := (large.directSum small).reindex (fillArrange a s)
  have hb := quaternaryOfReal (H.two.mul hw)
  rw [<- ap, show 4*s^2*(a+1) = 2*(s*(a+1))*(2*s) by ring]
  apply ComplexPattern.finish (by positivity) _ pat _ hb
  . simp [Label]; ring
  . intro r l
    cases r with
    | mk x u =>
      cases l with
      | mk y v =>
        rcases x with (i|i)|b <;> rcases y with (j|j)|c
        all_goals try cases b
        all_goals try cases c
        all_goals simp [fillArrange, arrange, primeLargeSeen, primeSmallSeen]

end Young.SignedOrders
