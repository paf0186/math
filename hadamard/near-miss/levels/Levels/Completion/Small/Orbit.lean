module

public import Levels.Completion.Small.Support.Last
import Mathlib.Tactic

/-! Transport the signed orbit of the entire square through both reductions. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Orbit
open Prefix

variable {q n : Nat} {X : Mat n} {p y : Pair q}

def Form (X : Mat n) (p : Pair q) : Prop :=
  Exists fun r : Labels q n => Exists fun c : Labels q n =>
  Exists fun u : Word q => Exists fun v : Word q => And (Signs u) (And (Signs v)
    (forall i j, p.rows i j = u i * v j * X (r i) (c j)))

theorem normal (z : Normal X q) : Form X z.p := by
  let s : Bool -> Int := fun b => if b then -1 else 1
  have hs : forall b, Sign (s b) := by unfold Sign; decide
  refine Exists.intro z.r (Exists.intro z.c (Exists.intro (fun i => s (z.u (z.r i)))
    (Exists.intro (fun j => s (z.v (z.c j))) (And.intro (fun i => hs _)
      (And.intro (fun j => hs _) ?_)))))
  intro i j
  have eq := congrFun (congrFun z.form (z.r i)) (z.c j)
  rw [Pair.square,label_apply] at eq
  rw [<- eq]
  cases a : z.u (z.r i) <;> cases b : z.v (z.c j) <;> simp [signed,s,a,b]

theorem relabel (h : Form X p) (r c : Equiv.Perm (Both q))
    (u v : Word q) (hu : Signs u) (hv : Signs v)
    (e : forall i j, y.rows i j = u i * v j * p.rows (r i) (c j)) : Form X y := by
  cases h with | intro a h =>
  cases h with | intro b h =>
  cases h with | intro f h =>
  cases h with | intro g h =>
    refine Exists.intro (r.trans a) (Exists.intro (c.trans b)
      (Exists.intro (fun i => u i * f (r i)) (Exists.intro (fun j => v j * g (c j))
        (And.intro (fun i => times (hu i) (h.1 _))
          (And.intro (fun j => times (hv j) (h.2.1 _)) ?_)))))
    intro i j
    rw [e,h.2.2]
    simp only [Equiv.trans_apply]
    ring

theorem perm_form (h : Form X p) (r c : Equiv.Perm (Idx q)) :
    Form X (permute p r c) := by
  apply relabel h (Equiv.sumCongr r r) (Equiv.sumCongr c c) (fun _ => 1) (fun _ => 1)
    (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
  rintro (i|i) (j|j) <;> rw [one_mul,one_mul] <;> rfl

def flipAt (a b : Vec q) : Both q -> Both q :=
  Sum.elim (fun i => if a i = b i then Sum.inl i else Sum.inr i)
    (fun i => if a i = b i then Sum.inr i else Sum.inl i)

def flips (a b : Vec q) : Equiv.Perm (Both q) :=
  let h : Function.Involutive (flipAt a b) := by
    rintro (i|i) <;> by_cases e : a i = b i <;> simp [flipAt,e]
  Equiv.mk (flipAt a b) (flipAt a b) h h

theorem sign_form (h : Form X p) {r t c d : Vec q}
    (hr : Signs r) (ht : Signs t) (hc : Signs c) (hd : Signs d) :
    Form X (changed p hr ht hc hd) := by
  apply relabel h (flips r t) (flips c d) (Sum.elim t t) (Sum.elim d d)
    (by rintro (i|i) <;> exact ht i) (by rintro (j|j) <;> exact hd j)
  rintro (i|i) (j|j) <;>
    rcases hr i with a|a <;> rcases ht i with b|b <;>
    rcases hc j with e|e <;> rcases hd j with f|f <;>
    simp [Pair.rows,Pair.keep,join,changed,change,flips,flipAt,a,b,e,f] <;> ring

def Covers (X : Mat n) (y : Pair q) (xs : Stage) : Prop :=
  forall z, Membership.mem xs z -> forall p : Pair q, Follows p z -> Form X p -> Form X y

theorem stage {xs ys : Stage} {inputs : List (Prod Shape (List Edge))}
    (rows : (inputs.map Prod.fst).toArray = xs) (ok : check q ys inputs = true)
    (hd : Covers X y ys) : Covers X y xs := by
  intro z hz p hp h
  rw [<- rows,List.mem_toArray] at hz
  cases List.mem_map.mp hz with | intro t ht =>
  cases t with | mk z' es =>
    change And _ (z' = z) at ht
    have eq := ht.2
    subst z'
    have a : valid q z ys es = true := List.all_eq_true.mp ok _ ht.1
    cases pick_row a hp with | intro e he =>
    cases advance he.2.1 he.2.2 with | intro r hr =>
    cases hr with | intro c hc =>
    cases hc with | intro w hw =>
      exact hd w hw.1 _ hw.2 (perm_form h r c)

theorem leaves {z : Shape} {xs : List Input}
    (witness : forall x, Membership.mem xs x -> forall (a : Valid q x),
      Form X (pair x a) -> Form X y)
    (h : reaches q xs z = true) (hu : Normalized (support z) p.U)
    (hv : Normalized (other q (support z)) p.V) (hp : Form X p) : Form X y := by
  cases covered hu p.low with | intro u a =>
  cases covered hv p.high with | intro v b =>
  simp only [reaches,Bool.and_eq_true] at h
  have hit := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h.2 u a.1) v b.1)
  let x := Input.mk u.toArray v.toArray
  have val : Valid q x := by
    unfold Valid
    dsimp only [x]
    rw [<- a.2, <- b.2]
    exact And.intro p.order (And.intro p.signs (And.intro (gram_dot.mp p.low) (gram_dot.mp p.high)))
  have e : p = pair x val := pair_eq a.2 b.2
  rw [e] at hp
  exact witness x hit val hp

theorem terminal {xs : List Input} {ys : Stage}
    (witness : forall x, Membership.mem xs x -> forall (a : Valid q x),
      Form X (pair x a) -> Form X y)
    (check : ys.toList.all (reaches q xs) = true) : Covers X y ys := by
  intro z hz p hp h
  have he := List.all_eq_true.mp check z (by simpa using hz)
  have hx := he
  simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at hx
  have h0 := both hp hx.1
  cases normalize_signs h0.1 with | intro r hr =>
  cases hr with | intro c a =>
  cases normalize_signs h0.2 with | intro t ht =>
  cases ht with | intro d b =>
    exact leaves witness he a.2.2 b.2.2 (sign_form h a.1 b.1 a.2.1 b.2.1)

end NearMiss.Levels.Completion.Small.Orbit
