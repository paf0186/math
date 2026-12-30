import Eight.RowSets
import Eight.RowTools

/- Young 2612.10047, Sections 5.1 and 7.2. -/
noncomputable section
namespace Young.Eight.Rows.Cycles
open Finset
open scoped Classical

variable {I X : Type} [DecidableEq X] {n m : Nat}

structure Move (I X : Type) where
  hit : I -> Prop
  a : X
  r : X

abbrev M (I X : Type) := I -> Counts X

namespace Move
variable (A B C : Move I X) (g h : M I X)

def perm (i : I) : Equiv.Perm X :=
  if A.hit i then Equiv.swap A.a A.r else Equiv.refl X

def act : M I X := fun i => relabel (A.perm i) (g i)

def diff : M I X := A.act g - g

theorem on (i : I) (p : A.hit i) :
    A.diff g i = relabel (Equiv.swap A.a A.r) (g i) - g i := by
  simp [diff, act, perm, p]

theorem off (i : I) (p : Not (A.hit i)) : A.diff g i = 0 := by
  funext s
  simp [diff, act, perm, p, relabel]

theorem vanishes (i : I) (p : g i = 0) : A.diff g i = 0 := by
  funext s
  simp [diff, act, p, relabel]

theorem diff_add : A.diff (g+h) = A.diff g + A.diff h := by
  funext i s
  simp only [diff, act, relabel, Pi.sub_apply, Pi.add_apply]
  abel

theorem act_eq : A.act g = A.diff g + g := (sub_add_cancel _ _).symm

variable [Fintype I]

omit [DecidableEq X] in
theorem sumPlus : univ.sum (g+h) = univ.sum g + univ.sum h :=
  sum_add_distrib

theorem flip {t : Nat} (h : Units n m t (univ.sum (A.diff g))) :
    Units n m t (-(univ.sum (A.diff g))) := by
  apply Units.flip (Equiv.swap A.a A.r) _ h
  funext s
  simp only [relabel, Finset.sum_apply, Pi.neg_apply, <- sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases p : A.hit i
  . rw [A.on g i p]
    simp [relabel]
  . simp [A.off g i p]

theorem single (base : univ.sum g = 0)
    (one : Units n m 1 (univ.sum (A.act g))) :
    Both (Units n m) 1 (univ.sum (A.diff g)) := by
  rw [act_eq, sumPlus, base, add_zero] at one
  exact oneMove one (A.flip g)

theorem pair (base : univ.sum g = 0)
    (a : Both (Units n m) 1 (univ.sum (A.diff g)))
    (b : Both (Units n m) 1 (univ.sum (B.diff g)))
    (both : Units n m 1 (univ.sum (A.act (B.act g)))) :
    Both (Units n m) 3 (univ.sum (A.diff (B.diff g))) := by
  rw [A.act_eq, B.act_eq, diff_add, sumPlus, sumPlus,
    sumPlus, base, add_zero] at both
  exact twoMoves Units.add a b both (A.flip _)

theorem triple (base : univ.sum g = 0)
    (a : Both (Units n m) 1 (univ.sum (A.diff g)))
    (b : Both (Units n m) 1 (univ.sum (B.diff g)))
    (c : Both (Units n m) 1 (univ.sum (C.diff g)))
    (ab : Both (Units n m) 3 (univ.sum (A.diff (B.diff g))))
    (ac : Both (Units n m) 3 (univ.sum (A.diff (C.diff g))))
    (bc : Both (Units n m) 3 (univ.sum (B.diff (C.diff g))))
    (all : Units n m 1 (univ.sum (A.act (B.act (C.act g))))) :
    Both (Units n m) 13 (univ.sum (A.diff (B.diff (C.diff g)))) := by
  refine threeMoves Units.add a b c ab ac bc ?_ (A.flip _)
  simp only [act_eq, diff_add, sumPlus, base, add_zero] at all
  convert all using 1
  abel

end Move

variable [Fintype X]

omit [DecidableEq X] in
theorem atom_perm (e : Equiv.Perm X) (p : X -> Prop) :
    relabel e (atom p) = atom (fun x => p (e.symm x)) := by
  have eq (q t : X -> Prop) : q = (fun x => t (e x)) <-> (fun x => q (e.symm x)) = t := by
    constructor
    . intro h; rw [h]; simp
    . intro h; rw [<- h]; simp
  funext s
  unfold relabel atom
  simp only [eq p s, eq (fun x => Not (p x)) s]

/-- A row permutation of the labels is usable if each column gets the
same new label on all the rows it meets. -/
structure Frame (I X : Type) [Fintype I] [DecidableEq I] (n : Nat) where
  W : Matrix I I Real
  lab : I -> X
  p : I -> X -> Prop
  gram : W * W.transpose = HSMul.hSMul (n : Real) (1 : Matrix I I Real)
  sign : forall i j, W i j = 0 \/ W i j = 1 \/ W i j = -1
  unique : forall i j k, Ne (W i j) 0 -> Ne (W i k) 0 -> lab j = lab k -> j = k
  sees : forall i x, p i x <-> Exists fun j => lab j = x /\ Ne (W i j) 0
  bal : defect p = 0

namespace Frame
variable [Fintype I] [DecidableEq I] (F : Frame I X n)

def rows : M I X := fun i => atom (F.p i)

def Fits (g : M I X) (keep : List X) : Prop :=
  Exists fun e : I -> Equiv.Perm X => Exists fun lab : I -> X =>
    (forall i j, Ne (F.W i j) 0 -> e i (F.lab j) = lab j) /\
    (forall i, g i = relabel (e i) (F.rows i)) /\
    forall i x, Membership.mem keep x -> e i x = x

omit [DecidableEq X] in
theorem fits (K : List X) : F.Fits F.rows K := by
  exact Exists.intro (fun _ => Equiv.refl X) (Exists.intro F.lab
    (And.intro (fun _ _ _ => rfl) (And.intro (fun _ => rfl) (fun _ _ _ => rfl))))

theorem realize {g : M I X} (fit : F.Fits g []) :
    Realizes n (Fintype.card I) (univ.sum g) := by
  cases fit with | intro e fit =>
  cases fit with | intro lab fit =>
  have compat := fit.1
  have eq := fit.2.1
  let q := fun i x => F.p i ((e i).symm x)
  have pat : Pattern n q := by
    refine Exists.intro F.W (Exists.intro lab (And.intro F.gram (And.intro ?sg ?inc)))
    case sg =>
      intro i j
      rcases F.sign i j with z | z | z <;> simp [z, Unitary.mem_iff]
    case inc =>
      intro i x
      have same (j : I) (h : Ne (F.W i j) 0) :
          lab j = x <-> F.lab j = (e i).symm x := by
        rw [<- compat i j h, Equiv.eq_symm_apply]
      by_cases hx : q i x
      . rw [ite_eq_left hx]
        cases (F.sees i _).mp hx with | intro j he =>
        have hj := he.1
        have nz := he.2
        rw [sum_eq_single j]
        . have h := (same j nz).mpr hj
          rcases (F.sign i j).resolve_left nz with z | z <;> simp [z,h]
        . intro k _ ne
          by_cases z : F.W i k = 0
          . simp [z]
          . exact ite_eq_right (fun he => ne (F.unique i k j z nz
              (((same k z).mp he).trans hj.symm)))
        . simp
      . rw [ite_eq_right hx]
        apply sum_eq_zero
        intro j _
        by_cases z : F.W i j = 0
        . simp [z]
        . exact ite_eq_right (fun he => hx ((F.sees i _).mpr
            (Exists.intro j (And.intro ((same j z).mp he) z))))
  let u := (Fintype.equivFin I).symm
  refine Exists.intro (fun i => q (u i)) (And.intro (pat.reindex u (fun _ _ => Iff.rfl)) ?_)
  rw [defect_atoms, <- u.sum_comp g]
  apply sum_congr rfl
  intro i _
  rw [eq, rows, atom_perm]

omit [DecidableEq X] in
theorem base : univ.sum F.rows = 0 := by
  rw [<- F.bal, defect_atoms]
  rfl

theorem unit {g : M I X} (size : m = 4 * Fintype.card I) (fit : F.Fits g []) :
    Units n m 1 (univ.sum g) := by
  have z := F.realize (F.fits [])
  rw [F.base] at z
  have h := (((F.realize fit).add z).add z).add z
  rw [add_zero, add_zero, add_zero] at h
  unfold Units
  rw [mul_one, size, show 4 * Fintype.card I = Fintype.card I + Fintype.card I +
    Fintype.card I + Fintype.card I by omega]
  exact h

def Safe (A : Move I X) : Prop :=
  Exists fun col => F.lab col = A.a /\
    (forall i, A.hit i <-> Ne (F.W i col) 0) /\
    forall i, A.hit i -> Not (F.p i A.r)

theorem change {A : Move I X} {g : M I X} {K : List X}
    (safe : F.Safe A) (clear : Not (Membership.mem K A.a) /\ Not (Membership.mem K A.r))
    (fit : F.Fits g (A.a :: A.r :: K)) : F.Fits (A.act g) K := by
  cases safe with | intro col safe =>
  cases fit with | intro e fit =>
  cases fit with | intro lab fit =>
  have fix := fit.2.2
  refine Exists.intro (fun i => (e i).trans (A.perm i))
    (Exists.intro (fun j => if j = col then A.r else lab j)
      (And.intro ?compat (And.intro ?row ?keep)))
  case compat =>
    intro i j nz
    rw [Equiv.trans_apply]
    have fa := fix i A.a (by simp)
    have fr := fix i A.r (by simp)
    by_cases hj : j = col
    . subst j
      have hit := (safe.2.1 i).mpr nz
      simp [Move.perm, hit, safe.1, fa]
    simp only [ite_eq_right hj]
    rw [<- fit.1 i j nz]
    by_cases hit : A.hit i
    . have neq (x : X) (f : e i x = x) (h : Ne (F.lab j) x) :
          Ne (e i (F.lab j)) x := fun he => h ((e i).injective (he.trans f.symm))
      have na : Ne (F.lab j) A.a := fun he =>
        hj (F.unique i j col nz ((safe.2.1 i).mp hit) (he.trans safe.1.symm))
      have nr : Ne (F.lab j) A.r := fun he => safe.2.2 i hit
        ((F.sees i _).mpr (Exists.intro j (And.intro he nz)))
      rw [Move.perm, ite_eq_left hit]
      exact Equiv.swap_apply_of_ne_of_ne (neq _ fa na) (neq _ fr nr)
    . simp [Move.perm, hit]
  case row =>
    intro i
    rw [Move.act, fit.2.1]
    rfl
  case keep =>
    intro i x hx
    rw [Equiv.trans_apply, fix i x (by simp [hx])]
    by_cases hit : A.hit i
    . rw [Move.perm, ite_eq_left hit]
      exact Equiv.swap_apply_of_ne_of_ne (fun e => clear.1 (e.subst hx))
        (fun e => clear.2 (e.subst hx))
    . simp [Move.perm, hit]

theorem costs (size : m = 4 * Fintype.card I) {A B C : Move I X}
    (sa : F.Safe A) (sb : F.Safe B) (sc : F.Safe C)
    (distinct : [A.a,A.r,B.a,B.r,C.a,C.r].Nodup) :
    Both (Units n m) 3 (univ.sum (A.diff (B.diff F.rows))) /\
    Both (Units n m) 13 (univ.sum (A.diff (B.diff (C.diff F.rows)))) := by
  have one (D : Move I X) (s : F.Safe D) := D.single F.rows F.base
    (F.unit size (F.change s (by simp) (F.fits _)))
  have two (D E : Move I X) (s : F.Safe D) (t : F.Safe E)
      (d : Not (Membership.mem [D.a,D.r] E.a) /\ Not (Membership.mem [D.a,D.r] E.r)) :=
    D.pair E F.rows F.base (one D s) (one E t)
      (F.unit size (F.change s (by simp) (F.change t d (F.fits _))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  have ab := two A B sa sb (by simp; grind)
  have ac := two A C sa sc (by simp; grind)
  have bc := two B C sb sc (by simp; grind)
  refine And.intro ab (A.triple B C F.rows F.base (one A sa) (one B sb) (one C sc)
    ab ac bc (F.unit size ?_))
  exact F.change sa (by simp) (F.change sb (by simp; grind)
    (F.change sc (by simp; grind) (F.fits _)))

end Frame
end Young.Eight.Rows.Cycles
