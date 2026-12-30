import Pairing.Matching
import Young.Pattern

open Matrix
namespace Young.Matching

variable {J L : Type} [Fintype L] [DecidableEq L] {S : J -> Finset L}
  {p : Matching S}

abbrev Orientation (p : Matching S) :=
  {u : J -> Bool // forall j, u (p.val j) = !(u j)}

open BalancedCounts

/-- There is one independent sign per unordered pair. -/
def orient (p : Matching S) (z : L) : Equiv (Index S z -> Bool) (Orientation p) := by
  let m := (classify S z).symm p
  let e := assemble m
  have step (i : Index S z) (b : Bool) : p.val (e (i, b)) = e (i, !b) := by
    have hp : ofPairs e (complementary m) = p := (classify S z).apply_symm_apply p
    exact (congrArg (fun q : Matching S => q.val (e (i, b))) hp).symm.trans
      (flip e (complementary m) i b)
  let s := fun (f : Index S z -> Bool) (j : J) =>
    Bool.xor (f (e.symm j).1) (e.symm j).2
  have value (f : Index S z -> Bool) (i : Index S z) (b : Bool) :
      s f (e (i, b)) = Bool.xor (f i) b := by simp [s]
  have rev (f : Index S z -> Bool) : forall j, s f (p.val j) = !(s f j) := by
    intro j
    rw [<- e.apply_symm_apply j]
    generalize e.symm j = x
    cases x with
    | mk i b => rw [step, value, value]; cases b <;> simp
  refine {
    toFun := fun f => Subtype.mk (s f) (rev f)
    invFun := fun u i => u.val (e (i, false))
    left_inv := ?left_inv
    right_inv := ?right_inv }
  case left_inv =>
    intro f
    funext i
    exact (value f i false).trans (Bool.xor_false _)
  case right_inv =>
    intro u
    apply Subtype.ext
    apply funext
    intro j
    rw [<- e.apply_symm_apply j]
    generalize e.symm j = x
    cases x with
    | mk i b =>
      change s (fun k => u.val (e (k, false))) (e (i, b)) = u.val (e (i, b))
      refine (value (fun k => u.val (e (k, false))) i b).trans ?_
      cases b
      case false => simp
      case true =>
        have h := u.property (e (i, false))
        rw [step] at h
        simpa using h.symm

theorem orientation_count [Fintype J] (p : Matching S) (z : L) {k : Nat}
    (rows : Fintype.card J = 2 * k) : Nat.card (Orientation p) = 2 ^ k := by
  have hc := Fintype.card_congr (assemble ((classify S z).symm p))
  rw [Fintype.card_prod, Fintype.card_bool, rows, Nat.mul_comm 2] at hc
  rw [Nat.card_congr (orient p z).symm, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hc]

noncomputable section

def sign (u : Orientation p) (j : J) : Real := if u.val j then -1 else 1

theorem sign_unit (u : Orientation p) (j : J) : Membership.mem (unitary Real) (sign u j) := by
  unfold sign
  split <;> constructor <;> simp

theorem sign_flip (u : Orientation p) (j : J) : sign u (p.val j) = -sign u j := by
  simp only [sign, u.property]
  cases u.val j <;> simp

variable [DecidableEq J]

def signed (u : Orientation p) : Matrix J J Real :=
  Matrix.of fun i j => if p.val i = j then sign u i else 0

theorem skew (u : Orientation p) : (signed u).transpose = -signed u := by
  ext i j
  by_cases h : p.val i = j
  case pos =>
    subst j
    simp [signed, p.property.1 i, sign_flip]
  case neg =>
    have h' : Not (p.val j = i) := fun he =>
      h (by rw [<- he, p.property.1 j])
    simp [signed, h, h']

variable [Fintype J]

theorem act (u : Orientation p) (A : Matrix J J Real) (i j : J) :
    (signed u * A) i j = sign u i * A (p.val i) j := by
  simp [Matrix.mul_apply, signed, ite_mul]

theorem square (u : Orientation p) : signed u * signed u = -1 := by
  ext i j
  rw [act]
  have sq (i : J) : sign u i * sign u i = 1 := by simpa using (sign_unit u i).1
  simp only [signed, of_apply, p.property.1 i, sign_flip]
  split <;> rename_i h <;> simp [sq, h]

theorem orthogonal (u : Orientation p) : (signed u).transpose * signed u = 1 := by
  rw [skew, neg_mul, square, neg_neg]

end
end Young.Matching
