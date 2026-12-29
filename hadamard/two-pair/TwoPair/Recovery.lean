module

public import TwoPair.Reuse

/-!
# Recovering pairing by independent translations

A shifted profile records the reversal mask of the translated word.
Given a pairing, the two set-intersection tests are independent.
-/

@[expose] public section

namespace TwoPair

variable {G : Type} [AddCommGroup G]

def recenter (f : Fin 4 → G → ℤ) (p : Fin 4 → Fin 4) (c : Fin 4 → G) (i : Fin 4) (x : G) :=
  f (p i) (c i + x)

def agrees (a b : G → ℤ) : Prop :=
  ∃ r s, ∀ x, a (r+x) * a (r-x) = b (s+x) * b (s-x)

variable [Fintype G] {f : Fin 4 → G → ℤ} {p : Fin 4 → Fin 4}

theorem Complementary.recenter (hf : Complementary f) (hp : Function.Bijective p)
    (c : Fin 4 → G) : Complementary (recenter f p c) := by
  refine ⟨fun i x => hf.sign (p i) (c i + x),fun d hd => Eq.trans ?_ (hf.zero _ hd)⟩
  refine Fintype.sum_equiv (Equiv.ofBijective _ hp) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.addLeft (c i)) _ _ fun x => ?_
  change f (p i) (c i + x) * f (p i) (c i + (x+d)) = _ * f (p i) (c i + x + d)
  rw [add_assoc]
  rfl

theorem recenter_iff (hf : Complementary f) (hp : Function.Bijective p) :
    (∃ c, Hyp 0 (recenter f p c)) ↔
      agrees (f (p 0)) (f (p 1)) ∧ agrees (f (p 2)) (f (p 3)) := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨⟨c 0,c 1,?_⟩,⟨c 2,c 3,?_⟩⟩
    · simpa only [recenter,sub_eq_add_neg,zero_add] using hc.masks 0 1 (by decide)
    · simpa only [recenter,sub_eq_add_neg,zero_add] using hc.masks 2 3 (by decide)
  rintro ⟨⟨a,b,e⟩,⟨c,d,k⟩⟩
  have hw := hf.recenter hp ![a,b,c,d]
  refine ⟨_,hw.sign,hw.zero,?_⟩
  intro i j hij x
  have h : i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by omega
  rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [recenter,← sub_eq_add_neg,e,k]

namespace Recovery

def a (i : Fin 4) (x : ZMod 3) : ℤ :=
  if x ∈ ![[],[1,2],[2],[2]] i then -1 else 1

def b (i : Fin 4) (x : ZMod 5) : ℤ :=
  if x ∈ ![[4],[1],[3,4],[1,3]] i then -1 else 1

def perm : Fin 4 → Fin 4 := ![0,3,1,2]
def shifts : Fin 4 → ZMod 3 × ZMod 5 := ![(2,0),(0,4),(2,3),(2,4)]

theorem inputs : Hyp 0 a ∧ Hyp 0 b ∧ CommonCut b := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  all_goals try unfold CommonCut
  all_goals decide +kernel

theorem bij : Function.Bijective perm := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

/-- Four translations and a permutation rescue this particular product. -/
theorem recovered : Hyp 0 (recenter (compose 0 0 a b) perm shifts) := by
  obtain ⟨ha,hb,hc⟩ := inputs
  have hz := (compose_complementary ha hb hc).recenter bij shifts
  exact ⟨hz.sign,hz.zero,by decide +kernel⟩

end Recovery
end TwoPair
