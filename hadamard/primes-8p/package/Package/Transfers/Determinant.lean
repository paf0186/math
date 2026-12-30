import Package.Transfers.Cells
import Primes8p.Transfer

/-! The constant determinant refinement of Farrell, primes-8p, Lemma 3.
The entry formulas in its proof give reflection cells. Swapping the columns
in each pair converts the cells to rotation form. -/

open Matrix
noncomputable section
namespace Young.SignedOrders
open Eight.Rows.Signed Primes8p Young.Aux

set_option autoImplicit false

local infixr:73 " .* " => HSMul.hSMul
local postfix:1024 "^T" => Matrix.transpose

private def Reflects {k p : Nat} (C : Conference (Line k) p) : Prop :=
  forall i j : Orbit k,
    C.mat (spot (i,true)) (spot (j,true)) = -C.mat (spot (i,false)) (spot (j,false)) /\
    C.mat (spot (i,true)) (spot (j,false)) = C.mat (spot (i,false)) (spot (j,true))

private def blockIndex {k : Nat} (e : Equiv (Orbit k) (Fin (k+1))) :
    Equiv (Prod (Orbit k) Bool) (Sum (Fin (k+1)) (Fin (k+1))) where
  toFun x := if x.2 then Sum.inr (e x.1) else Sum.inl (e x.1)
  invFun := Sum.elim (fun i => (e.symm i,false)) (fun i => (e.symm i,true))
  left_inv := by
    intro x
    cases x with
    | mk i b => cases b <;> simp
  right_inv := by intro x; cases x <;> simp

private theorem reflectingConference {k p : Nat} (hp : p.Prime) (res : p % 4 = 1)
    (size : p = 2*k+1) : Exists fun C : PairedConference k p => Reflects C.toConference := by
  have odd : Odd (k+1) := Exists.intro (k/2) (by omega)
  have eq : 2*(k+1)-1 = p := by omega
  choose A B h using conferenceBlocks odd (by rwa [eq])
  rw [eq] at h
  let idx : Equiv (Orbit k) (Fin (k+1)) := Fintype.equivFinOfCardEq (by simp [Orbit])
  let e := spot.symm.trans (blockIndex idx)
  let W := fromBlocks A B B (-A)
  let C := W.submatrix e e
  have wg : W * W^T = (p : Real) .* (1 : Matrix (Sum (Fin (k+1)) (Fin (k+1)))
      (Sum (Fin (k+1)) (Fin (k+1))) Real) := by
    unfold W
    rw [fromBlocks_transpose, fromBlocks_multiply, <- fromBlocks_one, fromBlocks_smul]
    simp [h.symmA, h.symmB, h.comm, h.energy, add_comm (B*B) (A*A)]
  have cg : C * C^T = (p : Real) .* (1 : Matrix (Line k) (Line k) Real) := by
    unfold C
    rw [transpose_submatrix, submatrix_mul_equiv, wg, submatrix_smul,
      Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]
  have off (i j : Line k) (ne : Ne i j) : Membership.mem (unitary Real) (C i j) := by
    have nij := e.injective.ne ne
    change Membership.mem (unitary Real) (W (e i) (e j))
    generalize e i = x, e j = y at *
    rcases x with x|x <;> rcases y with y|y
    . exact h.off x y (fun he => nij (congrArg Sum.inl he))
    . exact h.full x y
    . exact h.full x y
    . exact sign_neg (h.off x y (fun he => nij (congrArg Sum.inr he)))
  let conf : Conference (Line k) p :=
    { mat := C
      diag := by
        intro i
        change W (e i) (e i) = 0
        cases e i <;> simp [W, h.diag]
      sign := off
      gram := by
        intro i j
        simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using
          congrArg (fun D : Matrix (Line k) (Line k) Real => D i j) cg }
  have refl : Reflects conf := by
    intro i j
    simp [conf, C, W, e, blockIndex]
  let paired : PairedConference k p :=
    { toConference := conf
      within := fun i => (refl i i).2.symm
      across := by
        intro i j ne
        have aa := sign_sq (off (spot (i,false)) (spot (j,false))
          (spot.injective.ne (by simp [ne])))
        have bb := sign_sq (off (spot (i,false)) (spot (j,true))
          (spot.injective.ne (by simp)))
        have h1 := (refl i j).1
        have h2 := (refl i j).2
        change conf.mat (spot (i,false)) (spot (j,false)) *
          conf.mat (spot (i,false)) (spot (j,true)) *
          conf.mat (spot (i,true)) (spot (j,false)) *
          conf.mat (spot (i,true)) (spot (j,true)) = -1
        rw [h1,h2]
        calc
          _ = -(C (spot (i,false)) (spot (j,false))^2 *
              C (spot (i,false)) (spot (j,true))^2) := by dsimp only [conf]; ring
          _ = -1 := by rw [aa, bb, one_mul] }
  exact Exists.intro paired refl

private theorem outputReflection {k p : Nat} (C : PairedConference k p) (J : Seed k)
    (refl : Reflects C.toConference)
    (rot : forall i j : Fin k,
      J (i,true) (j,true) = J (i,false) (j,false) /\
      J (i,true) (j,false) = -J (i,false) (j,true))
    (i j : Groups k) (d t : Bool) :
    let A := output C J
    A (place (i,true), !d) (place (j,true), t) = -A (place (i,false), d) (place (j,false), t) /\
    A (place (i,true), !d) (place (j,false), t) = A (place (i,false), d) (place (j,true), t) := by
  have h1 (i j : Orbit k) := (refl i j).1
  have h2 (i j : Orbit k) := (refl i j).2
  have j1 (i j) := (rot i j).1
  have j2 (i j) := (rot i j).2
  have cc1 (i j : Fin k) := h1 (some i) (some j)
  have cc2 (i j : Fin k) := h2 (some i) (some j)
  have ce1 (i : Fin k) := h1 (some i) none
  have ce2 (i : Fin k) := h2 (some i) none
  have ec1 (j : Fin k) := h1 none (some j)
  have ec2 (j : Fin k) := h2 none (some j)
  have ee1 := h1 none none
  have ee2 := h2 none none
  simp only [spot, Equiv.coe_fn_mk] at cc1 cc2 ce1 ce2 ec1 ec2 ee1 ee2
  dsimp only
  rcases i with _ | (i | i) <;> rcases j with _ | (j | j) <;>
    cases d <;> cases t
  all_goals try by_cases he : i = j
  all_goals try subst j
  all_goals simp [place, output, mixed, raw, arrange, direct, block, mix, C.diag, *]

/-- The constant determinant version of the paired transfer at a prime
congruent to one modulo four. -/
theorem determinantTransfer {p : Nat} (hp : p.Prime) (res : p % 4 = 1)
    (h : Quaternary ((p-1)/2)) : Quaternary (2*p) := by
  let k := (p-1)/2
  have sz : p = 2*k+1 := by have := hp.two_le; unfold k; omega
  choose C refl using reflectingConference hp res sz
  choose J hj using cellsOfQuaternary h
  let q : Equiv (Fin (2*p)) (Prod (Groups k) Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Groups]; omega)).symm
  let flip : Equiv Bool Bool := Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not
  let r := (q.prodCongr (Equiv.refl Bool)).trans (Primes8p.pairing true)
  let c := (q.prodCongr flip).trans (Primes8p.pairing false)
  apply Cells.quaternary
  refine Exists.intro ((output C J).submatrix r c)
    (And.intro ((isHadamard_submatrix_equiv_iff _ _).mpr (outputHad hp sz C hj.1)) ?_)
  intro i j
  have hr := outputReflection C J refl hj.2 (q i).1 (q j).1 (q i).2 (q j).2
  simpa [r, c, Primes8p.pairing, flip] using And.intro hr.2 hr.1

end Young.SignedOrders
