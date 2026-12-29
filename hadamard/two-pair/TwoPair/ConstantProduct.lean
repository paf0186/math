module

public import TwoPair.BaseInput

/-!
# Strictness for the Golay examples at every common reflection

Independent translations are a separate question. The length 11 and
length 19 witnesses are checked against independent translations.
-/

@[expose] public section

namespace TwoPair

variable {G : Type} [AddCommGroup G] [Fintype G]

def Shared (h : G) (f : Fin 4 → G → ℤ) :=
  ∀ i j x, mask h (f i) x = mask h (f j) x

theorem Complementary.no_shared_of_constant [Nontrivial G] {f : Fin 4 → G → ℤ}
    (hf : Complementary f) (ho : Odd (Fintype.card G))
    (hp : ∀ x y, four f x = four f y) (h : G) : ¬Shared h f := by
  intro hm
  have he : Hyp h f := ⟨hf.sign,hf.zero,fun i j _ => hm i j⟩
  exact he.obstruction ho (hm 0 2) hp

/-- At each length two to a positive power plus one, the example works
for both tables with two pairs, and no shared reflection aligns all masks. -/
theorem power_no_shared (l : ℕ) :
    ∃ (h : ZMod (2^(l+1)+1)) (f : Fin 4 → ZMod (2^(l+1)+1) → ℤ),
      Hyp h f ∧ ∀ k, ¬Shared k f := by
  obtain ⟨h,f,hf,hc⟩ := power_input (l+1)
  have ho : Odd (Fintype.card (ZMod (2^(l+1)+1))) := by
    rw [ZMod.card,pow_succ']
    exact ⟨_,rfl⟩
  have h₂ : 0 < 2^(l+1) := pow_pos (by decide) _
  have : Fact (1 < 2^(l+1)+1) := ⟨by omega⟩
  refine ⟨h,f,hf,hf.complementary.no_shared_of_constant ho ?_⟩
  intro x y
  rw [four,four,hc,hc,IsSign.sq (IsSign.mul (hf.sign _ _) (hf.sign _ _)),
      IsSign.sq (IsSign.mul (hf.sign _ _) (hf.sign _ _))]

end TwoPair
