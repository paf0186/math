module

public import Levels.Completion.Parity
public import Levels.Completion.Pattern
public import Levels.Completion.Bessel

/-! Certificates for full transversals. The input is a pair of ternary
matrices. Each output row is a word of signs in the two halves. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset

variable {q n k : Nat}

namespace Pair

/-- A fixed choice permits k additions exactly when k different lines occur. -/
theorem adds_iff_lines (p : Pair q) : Iff (p.Adds k)
    (Exists fun f : Fin k -> Word q => And (forall i, p.Addition (f i))
      (forall i j, Ne i j -> And (Ne (f i) (f j)) (Ne (f i) (-f j)))) := by
  constructor
  . intro h
    cases h
    rename_i f h
    have hf := h.1
    have ho := h.2
    refine Exists.intro f (And.intro hf fun i j h => ?_)
    have z := ho i j h
    have e := signs_dot (hf j).1
    rw [Fintype.card_sum,Fintype.card_fin] at e
    have := p.order
    constructor
    . intro he
      rw [he,e] at z
      omega
    intro he
    rw [he,neg_dotProduct,e] at z
    omega
  intro h
  cases h
  rename_i f h
  exact Exists.intro f (And.intro h.1 fun i j ne => p.orthogonal_additions (h.1 i) (h.1 j)
    (h.2 i j ne).1 (h.2 i j ne).2)

/-- Every complete extension already contains every possible added line. -/
theorem lines_exhausted (p : Pair q) {f : Idx q -> Word q}
    (hf : forall i, p.Addition (f i))
    (ho : forall i j, Ne i j -> dotProduct (f i) (f j) = 0)
    {w : Word q} (hw : p.Addition w) :
    Exists fun i => Or (w = f i) (w = -f i) := by
  by_contra h
  have z (i) : dotProduct (f i) w = 0 := by
    rw [dotProduct_comm]
    exact p.orthogonal_additions hw (hf i)
      (fun e => h (Exists.intro i (Or.inl e))) (fun e => h (Exists.intro i (Or.inr e)))
  let r := standard q
  let H := label r r (Sum.elim p.keep f)
  have hh : IsHadamard H := p.fill hf ho r r
  let v : Fin (4*q) -> Int := fun j => w (r.symm j)
  have hv : H.mulVec v = 0 := by
    funext i
    rw [<- r.apply_symm_apply i]
    generalize r.symm i = j
    change dotProduct (H (r j)) v = 0
    rw [relabel_dot r]
    simp only [H,label_apply,v,Equiv.symm_apply_apply]
    cases j with
    | inl j => exact hw.2 j
    | inr j => exact z j
  have e := congrArg (fun M : Mat (4*q) => M.mulVec v) hh.transpose.2
  rw [transpose_transpose,<- mulVec_mulVec,hv,mulVec_zero,smul_mulVec,one_mulVec] at e
  have hq := p.order
  let i : Fin (4*q) := Fin.mk 0 (by omega)
  have hi : (0:Int) = ((4*q:Nat):Int) * v i := congrFun e i
  have hs : Sign (v i) := hw.1 _
  rcases hs with hs|hs <;> rw [hs] at hi <;> omega

end Pair

namespace Small

structure Input where
  u : Array Nat
  v : Array Nat
  deriving DecidableEq

structure Trial where
  bits : Nat
  rows : Array Nat

def decode (q : Nat) (xs : Array Nat) : Sq q := Matrix.of fun i j =>
  ((((xs[i.val]?.getD 0) >>> (2*j.val)) % 4 : Nat) : Int) - 1

def Valid (q : Nat) (x : Input) :=
  And (2 <= q) (And (forall i j, Sign (join (decode q x.v i) (decode q x.u i) j))
  (And (forall i j, dotProduct (decode q x.u i) (decode q x.u j) = if i=j then a q else 0)
       (forall i j, dotProduct (decode q x.v i) (decode q x.v j) = if i=j then b q else 0)))

instance (q : Nat) (x : Input) : Decidable (Valid q x) := by
  unfold Valid Sign
  infer_instance

def pair (x : Input) (h : Valid q x) : Pair q where
  order := h.1
  U := decode q x.u
  V := decode q x.v
  signs := h.2.1
  low := gram_dot.mpr h.2.2.1
  high := gram_dot.mpr h.2.2.2

def Trial.mask (t : Trial) (q : Nat) : Mask q := fun i => t.bits.testBit i.val

def Trial.extra (t : Trial) (q : Nat) (i : Idx q) : Word q := fun j =>
  if (t.rows[i.val]?.getD 0).testBit (Sum.elim Fin.val (fun k => 2*q+k.val) j)
    then -1 else 1

def Trial.Check (t : Trial) (q : Nat) (x : Input) : Prop :=
  And (forall i j, dotProduct (join (decode q x.v i)
    (twist (t.mask q) (decode q x.u) i)) (t.extra q j) = 0)
    (forall i j, Ne i j -> dotProduct (t.extra q i) (t.extra q j) = 0)

instance (t : Trial) (q : Nat) (x : Input) : Decidable (t.Check q x) := by
  unfold Trial.Check
  infer_instance

theorem Trial.complete {x : Input} (h : Valid q x) {t : Trial} (ht : t.Check q x) :
    ((pair x h).pick (t.mask q)).Complete := by
  refine Exists.intro (t.extra q) (And.intro (fun i => And.intro ?_ (fun j => ht.1 j i)) ht.2)
  intro j
  unfold extra
  split
  . exact Or.inr rfl
  exact Or.inl rfl

def covers (q : Nat) (t : Trial) :=
  Pattern.cells (2^(2*q)-1) t.bits (2*q)

theorem all_choices {x : Input} (h : Valid q x) (ts : List Trial)
    (ok : ts.all (fun t => decide (t.Check q x)) = true)
    (full : Pattern.table (covers q) ts = 2^(2^(2*q))-1) (s : Mask q) :
    ((pair x h).pick s).Complete := by
  let b := fun i : Nat => if hi : i < 2*q then s (Fin.mk i hi) else false
  cases Pattern.covers full b
  rename_i t hhit
  have ht := hhit.1
  have hit := hhit.2
  have eq : s = t.mask q := by
    funext i
    have bit : (2^(2*q)-1 : Nat).testBit i.val = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true i.isLt
    have he := Pattern.inside b _ _ _ hit i.val i.isLt bit
    simpa [b,i.isLt,Trial.mask] using he
  rw [eq]
  exact Trial.complete h (of_decide_eq_true (List.all_eq_true.mp ok t ht))

def verify (q : Nat) (p : Prod Input Trial) :=
  decide (Valid q p.1) && decide (p.2.Check q p.1)

theorem verified {ts : List (Prod Input Trial)} (h : ts.all (verify q) = true)
    {x : Input} {t : Trial} (ht : Membership.mem ts (x,t)) :
    Exists fun h : Valid q x => ((pair x h).pick (t.mask q)).Complete := by
  have e := List.all_eq_true.mp h (x,t) ht
  simp only [verify,Bool.and_eq_true] at e
  exact Exists.intro (of_decide_eq_true e.1) (Trial.complete _ (of_decide_eq_true e.2))

end Small
end NearMiss.Levels.Completion
