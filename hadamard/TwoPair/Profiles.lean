module

public import TwoPair.Recovery
public import TwoPair.Recursion

/-!
# Independent translations and products over a fibre

If two translated profiles match, their products along every fibre match.
Under a common symmetry in the first coordinate those products recover
the profiles on the second axis. This works for independent centres.
-/

@[expose] public section

namespace TwoPair

open Finset

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- Any three indices include at least one of these two forbidden pairs. -/
def Separated (f : Fin 4 → G → ℤ) : Prop :=
  ¬ agrees (f 0) (f 3) ∧ ¬ agrees (f 1) (f 2)

theorem agrees.swap {u v : G → ℤ} (h : agrees u v) : agrees v u := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨b,a,fun x => (he x).symm⟩

theorem Separated.no_triple {f : Fin 4 → G → ℤ} (hf : Separated f)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : G) (e : ∀ x, f i (a+x) * f i (a-x) = f j (b+x) * f j (b-x)) :
    ¬ ∀ x, f i (a+x) * f i (a-x) = f k (c+x) * f k (c-x) := by
  intro u
  have bad (r s : Fin 4) (hr : agrees (f r) (f s)) : r.val + s.val ≠ 3 := by
    intro he
    have w : (r=0 ∧ s=3) ∨ (r=1 ∧ s=2) ∨ (r=2 ∧ s=1) ∨ (r=3 ∧ s=0) := by omega
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hf.1 hr
    · exact hf.2 hr
    · exact hf.2 hr.swap
    · exact hf.1 hr.swap
  have := bad i j ⟨a,b,e⟩
  have := bad i k ⟨a,c,u⟩
  have := bad j k ⟨b,c,fun x => (e x).symm.trans (u x)⟩
  omega

theorem agrees.signs {a b : ℤ} (ha : IsSign a) (hb : IsSign b)
    {u v : G → ℤ} (h : agrees (fun x => a*u x) (fun x => b*v x)) : agrees u v := by
  obtain ⟨r,s,he⟩ := h
  refine ⟨r,s,fun x => ?_⟩
  specialize he x
  rw [mul_mul_mul_comm,ha.sq,one_mul,mul_mul_mul_comm b,hb.sq,one_mul] at he
  exact he

variable [Fintype G]

def fibre (f : G × H → ℤ) (y : H) : ℤ := ∏ x : G, f (x,y)

theorem agrees.fibre {u v : G × H → ℤ} (h : agrees u v) :
    agrees (TwoPair.fibre u) (TwoPair.fibre v) := by
  obtain ⟨⟨x,a⟩,⟨z,b⟩,he⟩ := h
  have calcProd (w : G × H → ℤ) (p : G) (q y : H) :
      (∏ t, w ((p,q)+(t,y)) * w ((p,q)-(t,y))) =
        TwoPair.fibre w (q+y) * TwoPair.fibre w (q-y) := by
    rw [prod_mul_distrib]
    exact congrArg₂ (· * ·) (Fintype.prod_equiv (Equiv.addLeft p) _ _ (fun _ => rfl))
      (Fintype.prod_equiv (Equiv.subLeft p) _ _ (fun _ => rfl))
  refine ⟨a,b,fun y => ?_⟩
  rw [← calcProd u x,← calcProd v z]
  exact Fintype.prod_congr _ _ (fun t => he (t,y))

omit [AddCommGroup G] in
theorem prod_sign {a : G → ℤ} (h : ∀ x, IsSign (a x)) : IsSign (∏ x, a x) := by
  have hu : (∏ x, a x) * (∏ x, a x) = 1 := by
    rw [← prod_mul_distrib]
    simp [(h _).sq]
  rw [← pow_two] at hu
  exact sq_eq_one_iff.mp hu

theorem prod_symm (ho : Odd (Fintype.card G)) {a : G → ℤ} (hs : ∀ x, IsSign (a x))
    (he : ∀ x, a (-x) = a x) : (∏ x, a x) = a 0 := by
  classical
  rw [← mul_prod_erase _ _ (mem_univ (0:G))]
  suffices (∏ x ∈ univ.erase (0:G), a x) = 1 by rw [this,mul_one]
  refine prod_involution (fun x _ => -x) ?_ ?_ ?_ (by simp)
  · intro x _
    rw [he,(hs _).sq]
  · exact fun _ hx _ e => (mem_erase.mp hx).1 (Bin.no_fixed ho e)
  · simp

omit [AddCommGroup H] in
/-- Only the products at two positions of the second coordinate have to
be invariant under reflection of the first coordinate. -/
theorem fibre_profile (ho : Odd (Fintype.card G)) {u : G × H → ℤ}
    (hs : ∀ p, IsSign (u p)) (he : ∀ x y z, u (-x,y)*u (-x,z) = u (x,y)*u (x,z))
    (y z : H) : fibre u y * fibre u z = u (0,y) * u (0,z) := by
  rw [fibre,fibre,← prod_mul_distrib]
  exact prod_symm ho (fun _ => (hs _).mul (hs _)) (fun x => he x y z)

theorem agrees.axis (ho : Odd (Fintype.card G)) {u v : G × H → ℤ}
    (hu : ∀ p, IsSign (u p)) (hv : ∀ p, IsSign (v p))
    (e : ∀ x y z, u (-x,y)*u (-x,z) = u (x,y)*u (x,z))
    (d : ∀ x y z, v (-x,y)*v (-x,z) = v (x,y)*v (x,z))
    (h : agrees u v) : agrees (fun y => u (0,y)) (fun y => v (0,y)) := by
  obtain ⟨r,s,hr⟩ := h.fibre
  exact ⟨r,s,fun y => (fibre_profile ho hu e _ _).symm.trans
    ((hr y).trans (fibre_profile ho hv d _ _))⟩

end TwoPair
