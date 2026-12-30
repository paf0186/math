module

public import Levels.ThreeCut
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Recovering a signed column from the equations on the large block. -/
@[expose] public section
namespace NearMiss.Levels.ThreeCut
open Cutoff Finset
variable {n : Nat} {X : Mat n} {R C : Finset (Fin n)}
  {i j k c p q : Fin n}

def coeff (X : Mat n) (i p q c : Fin n) : Int :=
  defect X.transpose c p * X i p + defect X.transpose c q * X i q

theorem coefficients (hx : IsSign X) (s : Cut X.transpose C)
    (hp : Not (Membership.mem C p)) (hq : Not (Membership.mem C q))
    (hc : Membership.mem C c) (i : Fin n) :
    Or (coeff X i p q c = 0) (Or (coeff X i p q c = 4) (coeff X i p q c = -4)) := by
  unfold coeff
  rcases s.across hc hp with a|a <;> rcases s.across hc hq with b|b <;>
    rcases hx i p with e|e <;> rcases hx i q with f|f <;> rw [a,b,e,f] <;> decide

theorem effect (hx : IsSign X) (r : Cut X R) (s : Cut X.transpose C)
    (hij : Ne i j) (hik : Ne i k) (hjk : Ne j k) (hr : R = {i,j,k})
    (hp : Not (Membership.mem C p)) (hq : Not (Membership.mem C q))
    (hpj : X i p * X j p = 1) (hpk : X i p * X k p = 1)
    (hqj : X i q * X j q = -1) (hqk : X i q * X k q = -1)
    (l : Fin n) (hl : Not (Membership.mem R l)) :
    (C.sum fun d => X l d * coeff X i p q d) = 2 * defect X i l := by
  have hp' := ax r s hl hp
  have hq' := ax r s hl hq
  have aux (v : Fin n) : X i v * X i v = 1 := by rcases hx i v with a|a <;> simp [a]
  have calc1 (v : Fin n) (e : Int) (hj : X i v * X j v = e) (hk : X i v * X k v = e)
      (h : (R.sum fun a => defect X a l * X a v) =
        C.sum fun d => X l d * defect X.transpose d v) :
      (C.sum fun d => X l d * defect X.transpose d v) * X i v =
        defect X i l + (defect X j l + defect X k l) * e := by
    rw [<- h,hr,sum_insert (by simp [hij,hik]),sum_pair hjk]
    rw [add_mul,add_mul,mul_assoc,aux,mul_one,mul_assoc,mul_assoc,
      mul_comm (X j v) (X i v),mul_comm (X k v) (X i v),hj,hk,add_mul]
  simp only [coeff,mul_add,<- mul_assoc,sum_add_distrib,<- sum_mul,
    calc1 p 1 hpj hpk hp',calc1 q (-1) hqj hqk hq']
  ring

theorem align {u v : Int} (hu : Or (u = 4) (u = -4)) (hv : Or (v = 4) (v = -4)) :
    Exists fun w : Int => And (Or (w = 1) (w = -1)) (forall x y : Int,
      Or (x = 1) (x = -1) -> Or (y = 1) (y = -1) -> x*y = w -> x*u = y*v) := by
  by_cases he : u = v
  . refine Exists.intro 1 (And.intro (Or.inl rfl) ?_)
    intro x y hx hy h
    subst v
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
      rw [hx,hy] at h <;> try contradiction
    all_goals rw [hx,hy]
  have e : v = -u := by omega
  refine Exists.intro (-1) (And.intro (Or.inr rfl) ?_)
  intro x y hx hy h
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    rw [hx,hy] at h <;> try contradiction
  all_goals rw [hx,hy,e]; ring

theorem sparse (hx : IsSign X) (hn : 12 < n) (r : Cut X R) (s : Cut X.transpose C)
    (hi : Membership.mem R i) (z : Fin n -> Int)
    (hz : forall c, Membership.mem C c -> Or (z c = 0) (Or (z c = 4) (z c = -4)))
    (he : forall l, Not (Membership.mem R l) ->
      (C.sum fun d => X l d * z d) = 2 * defect X i l) :
    Exists fun c => And (Membership.mem C c) (And (Or (z c = 4) (z c = -4))
      (forall l, Not (Membership.mem R l) -> X l c * z c = 2 * defect X i l)) := by
  cases card_eq_three.mp s.card
  rename_i a h
  cases h
  rename_i b h
  cases h
  rename_i d h
  have hab := h.1
  have had := h.2.1
  have hbd := h.2.2.1
  have hs := h.2.2.2
  have ha : Membership.mem C a := by simp [hs]
  have hb : Membership.mem C b := by simp [hs]
  have hd : Membership.mem C d := by simp [hs]
  have eq (l : Fin n) (hl : Not (Membership.mem R l)) :
      X l a * z a + (X l b * z b + X l d * z d) = 2 * defect X i l := by
    simpa only [hs,sum_insert (by simp [hab,had] : Not (Membership.mem ({b,d} : Finset _) a)),
      sum_pair hbd] using he l hl
  have hsome : (compl R).Nonempty := card_pos.mp (by have := r.card_large; omega)
  cases hsome with | intro l hl =>
    have hl' := mem_compl.mp hl
    have width {u v : Int} (hu : Or (u = 1) (u = -1))
        (hv : Or (v = 4) (v = -4)) : Or (u*v = 4) (u*v = -4) := by
      rcases hu with h|h <;> rw [h] <;> omega
    have parity (c : Fin n) (hc : Membership.mem C c) :
        Or (X l c * z c = 0) (Or (X l c * z c = 4) (X l c * z c = -4)) := by
      rcases hz c hc with h|h
      . exact Or.inl (by rw [h,mul_zero])
      exact Or.inr (width (hx l c) h)
    have pa := parity a ha
    have pb := parity b hb
    have pd := parity d hd
    have e := eq l hl'
    have dl := r.across hi hl'
    have one (c : Fin n) :
        Iff (z c = 0) (X l c * z c = 0) := by
      rcases hx l c with h|h <;> simp [h]
    have za := one a
    have zb := one b
    have zd := one d
    have tri : Not (And (Ne (z a) 0) (And (Ne (z b) 0) (Ne (z d) 0))) := by
      intro all
      have ua := (hz a ha).resolve_left all.1
      have ub := (hz b hb).resolve_left all.2.1
      have ud := (hz d hd).resolve_left all.2.2
      cases align ua ub with | intro u hu =>
        cases align ua ud with | intro v hv =>
          cases pattern hx.transpose hn (s.orth ha hb hab) (s.orth ha hd had)
              (s.orth hb hd hbd) hu.1 hv.1 r.card with | intro t ht =>
            have ab := hu.2 _ _ (hx t a) (hx t b) ht.2.1
            have ad := hv.2 _ _ (hx t a) (hx t d) ht.2.2
            have f := eq t ht.1
            have g := r.across hi ht.1
            have w := width (hx t a) ua
            omega
    have unique : Or (And (Ne (z a) 0) (And (z b = 0) (z d = 0)))
        (Or (And (Ne (z b) 0) (And (z a = 0) (z d = 0)))
           (And (Ne (z d) 0) (And (z a = 0) (z b = 0)))) := by omega
    rcases unique with hu|hu|hu
    . refine Exists.intro a (And.intro ha (And.intro ((hz a ha).resolve_left hu.1) ?_))
      intro t ht
      simpa [hu.2.1,hu.2.2] using eq t ht
    . refine Exists.intro b (And.intro hb (And.intro ((hz b hb).resolve_left hu.1) ?_))
      intro t ht
      simpa [hu.2.1,hu.2.2] using eq t ht
    . refine Exists.intro d (And.intro hd (And.intro ((hz d hd).resolve_left hu.1) ?_))
      intro t ht
      simpa [hu.2.1,hu.2.2] using eq t ht

end NearMiss.Levels.ThreeCut
