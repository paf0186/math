import Obstructions.CountingClaims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite independent rules, Farrell 2612.09452v1, Section 7.2. -/

namespace Obstructions

structure Rule {S : Type} (d : S -> Nat) where
  arity : Nat
  src : Fin arity -> S
  dst : S
  vector : ((i : Fin arity) -> Vec (d (src i))) -> Vec (d dst)
  length : (Fin arity -> Real) -> Real
  vector_affine : forall i x, exists f : AffineMap Real (Vec (d (src i))) (Vec (d dst)),
    forall v, vector (Function.update x i v) = f v
  length_affine : forall i x, exists q c : Real, forall t,
    length (Function.update x i t) = q * t + c

structure System (S : Type) where
  dim : S -> Nat
  h : forall s, Vec (dim s) -> Real
  quad : forall s, Quadratic (h s)
  bounded : forall s, exists a, forall v, a <= h s v
  seed : forall s, Set (Vec (dim s))
  finite : forall s, (seed s).Finite
  size : Nat
  rule : Fin size -> Rule dim

namespace System
variable {S : Type} (G : System S)

inductive Reach : forall s, Vec (G.dim s) -> Prop where
  | base (s x) : Membership.mem (G.seed s) x -> Reach s x
  | step (j : Fin G.size) (v : (i : Fin (G.rule j).arity) -> Vec (G.dim ((G.rule j).src i))) :
    (forall i, Reach ((G.rule j).src i) (v i)) ->
    Reach (G.rule j).dst ((G.rule j).vector v)

structure Valid : Prop where
  natural : forall s v, G.Reach s v -> exists n : Nat, G.h s v = (n : Real)
  identity : forall (j : Fin G.size) (v : (i : Fin (G.rule j).arity) ->
      Vec (G.dim ((G.rule j).src i))), (forall i, G.Reach ((G.rule j).src i) (v i)) ->
      G.h (G.rule j).dst ((G.rule j).vector v) =
        (G.rule j).length (fun i => G.h ((G.rule j).src i) (v i))

def vals (s : S) : Set Real := {t | exists x, G.Reach s x /\ G.h s x = t}
def lengths : Set Real := {t | exists s, Membership.mem (G.vals s) t}

def Arrow (s t : S) (q c : Real) : Prop :=
  exists f : AffineMap Real (Vec (G.dim s)) (Vec (G.dim t)),
    forall x, G.Reach s x -> G.Reach t (f x) /\ G.h t (f x) = q * G.h s x + c

def Path (s t : S) : Prop := exists q c, 0 < q /\ G.Arrow s t q c

variable {G} {s t u : S} {q c a b : Real}

theorem nat_val (hG : G.Valid) {n} (hn : Membership.mem (G.vals s) n) :
    exists k : Nat, n = (k : Real) := by
  refine Exists.elim hn ?_
  intro x hx
  rw [<- hx.2]
  exact hG.natural s x hx.1

theorem val_nonneg (hG : G.Valid) {n} (hn : Membership.mem (G.vals s) n) :
    0 <= n := by
  refine Exists.elim (nat_val hG hn) ?_
  intro k hk
  rw [hk]
  exact Nat.cast_nonneg k

theorem Arrow.maps (p : G.Arrow s t q c) {n} (hn : Membership.mem (G.vals s) n) :
    Membership.mem (G.vals t) (q * n + c) := by
  refine Exists.elim hn ?_
  intro x hx
  rw [<- hx.2]
  refine Exists.elim p ?_
  intro f hf
  exact Exists.intro (f x) (hf x hx.1)

theorem Arrow.comp (p : G.Arrow t u a b) (r : G.Arrow s t q c) :
    G.Arrow s u (a * q) (a * c + b) := by
  refine Exists.elim p ?_
  intro f hf
  refine Exists.elim r ?_
  intro g hg
  refine Exists.intro (f.comp g) (fun x hx => ?_)
  have hgx := hg x hx
  refine And.intro (hf _ hgx.1).1 ?_
  rw [AffineMap.comp_apply, (hf _ hgx.1).2, hgx.2]
  ring

theorem Path.refl (G : System S) (s : S) : G.Path s s :=
  Exists.intro 1 (Exists.intro 0 (And.intro one_pos
    (Exists.intro (AffineMap.id Real _) (fun x hx => And.intro hx (by simp)))))

theorem Path.trans (p : G.Path s t) (r : G.Path t u) : G.Path s u := by
  refine Exists.elim p ?_
  intro q hq
  refine Exists.elim hq ?_
  intro c hc
  refine Exists.elim r ?_
  intro a ha
  refine Exists.elim ha ?_
  intro b hb
  exact Exists.intro _ (Exists.intro _ (And.intro (mul_pos hb.1 hc.1) (hb.2.comp hc.2)))

theorem inputs (G : System S) (j : Fin G.size) {x : Fin (G.rule j).arity -> Real}
    (hx : forall i, Membership.mem (G.vals ((G.rule j).src i)) (x i)) :
    exists v : (i : Fin (G.rule j).arity) -> Vec (G.dim ((G.rule j).src i)),
      (forall i, G.Reach ((G.rule j).src i) (v i)) /\
      (fun i => G.h ((G.rule j).src i) (v i)) = x := by
  unfold vals at hx
  simp only [Set.mem_ofPred_eq] at hx
  choose v hv he using hx
  exact Exists.intro v (And.intro hv (funext he))

theorem rule_val (hG : G.Valid) (j : Fin G.size) {x : Fin (G.rule j).arity -> Real}
    (hx : forall i, Membership.mem (G.vals ((G.rule j).src i)) (x i)) :
    Membership.mem (G.vals (G.rule j).dst) ((G.rule j).length x) := by
  refine Exists.elim (G.inputs j hx) ?_
  intro v h
  rw [<- h.2]
  exact Exists.intro _ (And.intro (.step j v h.1) (hG.identity j v h.1))

theorem freeze (hG : G.Valid) (j : Fin G.size) (i : Fin (G.rule j).arity)
    {x : Fin (G.rule j).arity -> Real}
    (hx : forall k, Membership.mem (G.vals ((G.rule j).src k)) (x k)) :
    exists q c, G.Arrow ((G.rule j).src i) (G.rule j).dst q c /\
      (G.rule j).length x = q * x i + c /\
      forall t, (G.rule j).length (Function.update x i t) = q * t + c := by
  refine Exists.elim (G.inputs j hx) ?_
  intro v h
  rw [<- h.2]
  refine Exists.elim ((G.rule j).length_affine i (fun k => G.h ((G.rule j).src k) (v k))) ?_
  intro q hq
  refine Exists.elim hq ?_
  intro c eq
  refine Exists.elim ((G.rule j).vector_affine i v) ?_
  intro f hf
  have e := eq (G.h _ (v i))
  rw [Function.update_eq_self] at e
  refine Exists.intro q (Exists.intro c (And.intro ?_ (And.intro e eq)))
  refine Exists.intro f (fun w hw => ?_)
  have hu : forall k, G.Reach ((G.rule j).src k) (Function.update v i w k) := by
    intro k
    by_cases he : k = i
    . subst k
      simpa
    rw [Function.update_of_ne he]
    exact h.1 k
  rw [<- hf]
  refine And.intro (.step j _ hu) ?_
  rw [hG.identity j _ hu, <- eq]
  congr 1
  funext k
  by_cases he : k = i
  . subst k
    simp
  simp [Function.update_of_ne he]

end System
end Obstructions
