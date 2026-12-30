import Primes8p.Mixed
import Primes8p.Conference

open Matrix
noncomputable section
namespace Young.Primes8p
open Aux

local infixr:73 " .* " => HSMul.hSMul
local postfix:1024 "^T" => Matrix.transpose
variable {k p : Nat}

abbrev Groups (k : Nat) := Option (Sum (Fin k) (Fin k))

def place : Equiv (Prod (Groups k) Bool) (Label (Point k)) where
  toFun
    | (none,b) => .inr b
    | (some (.inl i),b) => .inl (.inl (i,b))
    | (some (.inr i),b) => .inl (.inr (i,b))
  invFun
    | .inr b => (none,b)
    | .inl (.inl (i,b)) => (some (.inl i),b)
    | .inl (.inr (i,b)) => (some (.inr i),b)
  left_inv := by
    intro a
    cases a with | mk i b =>
    cases i with
    | none => rfl
    | some s => cases s <;> rfl
  right_inv := by
    intro a
    cases a with
    | inr b => rfl
    | inl s => cases s <;> rfl

def pairing (flip : Bool) : Equiv (Prod (Prod (Groups k) Bool) Bool)
    (Prod (Label (Point k)) Bool) where
  toFun x := (place (x.1.1, x.2), x.1.2 ^^ (x.2 && flip))
  invFun x := (((place.symm x.1).1, x.2 ^^ ((place.symm x.1).2 && flip)),
    (place.symm x.1).2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

abbrev Seed (k : Nat) := Matrix (Point k) (Point k) Real

def raw (C : PairedConference k p) (J : Seed k) :=
  direct (direct C.mat C.mat) (block J 1)

def output (C : PairedConference k p) (J : Seed k) :=
  mixed (raw C J) (arrange true) (arrange false)

theorem outputHad (hp : p.Prime) (size : p = 2*k+1)
    (C : PairedConference k p) {J : Seed k} (hj : J.IsHadamard) :
    (output C J).IsHadamard := by
  have hp2 := hp.two_le
  have cg : C.mat * C.mat^T = (p : Real) .* (1 : Matrix (Line k) (Line k) Real) := by
    ext i j
    simp [Matrix.mul_apply, C.gram, Matrix.one_apply]
  have jg : J * J^T = ((2*k : Nat) : Real) .* (1 : Matrix (Point k) (Point k) Real) := by
    simpa [Point, Nat.mul_comm 2 k, mul_comm] using hj.mul_conjTranspose
  have wg : block J 1 * (block J 1)^T = (p : Real) .* (1 : Matrix (Sum (Point k) (Point k)) (Sum (Point k) (Point k)) Real) := by
    have eq : ((2*k : Nat) : Real) + 1 = p := by exact_mod_cast size.symm
    rw [<- eq]
    exact blockGram (by exact_mod_cast (show Ne (2*k) 0 by omega))
      one_ne_zero jg (by simp) (by simp)
  exact mixedHad hp.pos _ _ _ (by simp [Label, Point]; omega)
    (directGram (directGram cg cg) wg) (balanced C.toConference J hj)

private def sg (b : Bool) : Real := if b then -1 else 1

private def cell (C : PairedConference k p) (J : Seed k)
    (i j : Groups k) (d t : Bool) :=
  let H := output C J
  H (place (i,false), d) (place (j,false), t) *
  H (place (i,false), d) (place (j,true), t) *
  H (place (i,true), !d) (place (j,false), t) *
  H (place (i,true), !d) (place (j,true), t)

private theorem ordinary (C : PairedConference k p) (J : Seed k)
    (i j : Point k) (d t : Bool) :
    let v := C.mat (.inl i) (.inl j) + (if i = j then sg d * sg t else 0)
    let A := output C J
    A (.inl (.inl i), d) (.inl (.inl j), t) = v /\
    A (.inl (.inr i), d) (.inl (.inr j), t) = v /\
    A (.inl (.inl i), d) (.inl (.inr j), t) = -(sg d * sg t * J j i) /\
    A (.inl (.inr i), d) (.inl (.inl j), t) = sg d * sg t * J i j := by
  cases d <;> cases t <;> by_cases e : i = j <;>
    simp [output, mixed, raw, arrange, direct, block, mix, sg, e,
      sub_eq_add_neg]

private theorem edge (C : PairedConference k p) (J : Seed k)
    (i : Point k) (b d t : Bool) :
    let A := output C J
    A (.inl (.inl i), d) (.inr b, t) = C.mat (.inl i) (.inr b) /\
    A (.inl (.inr i), d) (.inr b, t) = sg t * C.mat (.inl i) (.inr b) /\
    A (.inr b, d) (.inl (.inl i), t) = C.mat (.inr b) (.inl i) /\
    A (.inr b, d) (.inl (.inr i), t) = sg d * C.mat (.inr (!b)) (.inl i) := by
  cases d <;> cases t <;>
    simp [output, mixed, raw, arrange, direct, block, mix, sg]

private theorem extras (C : PairedConference k p) (J : Seed k) (d t : Bool) :
    cell C J none none d t = -1 := by
  have w := C.within none
  simp [spot] at w
  have s := square (C.sign (.inr true) (.inr false) (by simp))
  cases d <;> cases t <;>
    simp [cell, output, mixed, raw, place, arrange, direct, block, mix,
      C.diag, w, s]

private theorem edges (C : PairedConference k p) (J : Seed k)
    (i : Fin k) (d t : Bool) :
    cell C J (some (.inl i)) none d t = -1 /\
    cell C J (some (.inr i)) none d t = -1 /\
    cell C J none (some (.inl i)) d t = -1 /\
    cell C J none (some (.inr i)) d t = -1 := by
  have f := C.across (some i) none (by simp)
  have g := C.across none (some i) (by simp)
  simp [spot] at f g
  have a (x b u v) := (edge C J x b u v).1
  have b (x y u v) := (edge C J x y u v).2.1
  have e (x y u v) := (edge C J x y u v).2.2.1
  have l (x y u v) := (edge C J x y u v).2.2.2
  simp only [cell, place, Equiv.coe_fn_mk, a, b, e, l]
  refine And.intro f (And.intro ?_ (And.intro g ?_))
  . cases t <;> simpa [sg] using f
  . cases d <;> simp [sg] <;> rw [<- g] <;> ring

private theorem mainCells (C : PairedConference k p) (J : Seed k)
    (tiles : forall i j, J (i,false) (j,false) * J (i,false) (j,true) *
      J (i,true) (j,false) * J (i,true) (j,true) = -1)
    (i j : Fin k) (d t : Bool) :
    cell C J (some (.inl i)) (some (.inl j)) d t = -1 /\
    cell C J (some (.inr i)) (some (.inr j)) d t = -1 /\
    cell C J (some (.inl i)) (some (.inr j)) d t = -1 /\
    cell C J (some (.inr i)) (some (.inl j)) d t = -1 := by
  have a (x y u v) := (ordinary C J x y u v).1
  have b (x y u v) := (ordinary C J x y u v).2.1
  have e (x y u v) := (ordinary C J x y u v).2.2.1
  have l (x y u v) := (ordinary C J x y u v).2.2.2
  simp only [cell, place, Equiv.coe_fn_mk, a, b, e, l]
  refine And.intro ?same (And.intro ?same' (And.intro ?cross ?other))
  case same =>
    by_cases eq : i = j
    . subst j
      have w := C.within (some i)
      simp [spot] at w
      have s := square (C.sign (.inl (i,true)) (.inl (i,false)) (by simp))
      cases d <;> cases t <;> simp [sg, C.diag, w, s]
    . simpa [spot, eq] using C.across (some i) (some j) (by simp [eq])
  case same' =>
    by_cases eq : i = j
    . subst j
      have w := C.within (some i)
      simp [spot] at w
      have s := square (C.sign (.inl (i,true)) (.inl (i,false)) (by simp))
      cases d <;> cases t <;> simp [sg, C.diag, w, s]
    . simpa [spot, eq] using C.across (some i) (some j) (by simp [eq])
  case cross =>
    cases d <;> cases t <;> simp [sg] <;> rw [<- tiles j i] <;> ring
  case other =>
    cases d <;> cases t <;> simpa [sg] using tiles i j

theorem transfer {r : Nat} (hr : r.Prime) (res : r % 4 = 1)
    (h : Tiled ((r-1)/2)) : Tiled (2*r) := by
  let n := (r-1)/2
  have size : r = 2*n+1 := by unfold n; omega
  refine (pairedConference hr res size).elim fun C => h.elim fun J hj => ?_
  let A := output C J
  let q : Equiv (Fin (2*r)) (Prod (Groups n) Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Groups]; omega)).symm
  let toPairs (b : Bool) := (q.prodCongr (Equiv.refl Bool)).trans (pairing b)
  refine Exists.intro (A.submatrix (toPairs true) (toPairs false))
    (And.intro ((isHadamard_submatrix_equiv_iff _ _).mpr (outputHad hr size C hj.1)) ?_)
  intro i j
  suffices allCells : forall x y : Prod (Groups n) Bool, cell C J x.1 y.1 x.2 y.2 = -1 by
    simpa [toPairs, pairing, A, cell] using allCells (q i) (q j)
  rintro x y
  cases x with | mk i d =>
  cases y with | mk j t =>
  cases i with
  | none =>
    cases j with
    | none => exact extras C J d t
    | some j =>
      cases j with
      | inl j => exact (edges C J j d t).2.2.1
      | inr j => exact (edges C J j d t).2.2.2
  | some i =>
    cases j with
    | none =>
      cases i with
      | inl i => exact (edges C J i d t).1
      | inr i => exact (edges C J i d t).2.1
    | some j =>
      cases i with
      | inl i =>
        cases j with
        | inl j => exact (mainCells C J hj.2 i j d t).1
        | inr j => exact (mainCells C J hj.2 i j d t).2.2.1
      | inr i =>
        cases j with
        | inl j => exact (mainCells C J hj.2 i j d t).2.2.2
        | inr j => exact (mainCells C J hj.2 i j d t).2.1

end Young.Primes8p
