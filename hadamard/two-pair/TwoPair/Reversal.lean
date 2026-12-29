module

public import TwoPair.Reuse

/-!
# Recognizing a common cut up to individual reversals

A pair of bits suffices even if all sixteen reversal choices are allowed.
Reorienting the words changes neither their masks nor their correlations.
-/

@[expose] public section

namespace TwoPair

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def reorient (h : G) (f : Fin 4 → G → ℤ) (b : Fin 4 → Bool) (i : Fin 4) : G → ℤ :=
  if b i then reflected h (f i) else f i

def toggle (b : Bool) (a : ℤ) : ℤ := if b then a else 1

def Reversible (h : G) (f : Fin 4 → G → ℤ) : Prop :=
  ∃ b c : Bool, ∀ x, four f x =
    toggle b (mask h (f 0) x) * toggle c (mask h (f 2) x)

variable {h : G} {f : Fin 4 → G → ℤ}

omit [AddCommGroup G] in
theorem common_iff_four (hf : Signs f) : CommonCut f ↔ ∀ x, four f x = 1 := by
  apply forall_congr'
  intro x
  exact (IsSign.mul (hf 0 x) (hf 1 x)).mul_iff.symm

theorem Signs.reorient (hf : Signs f) (h : G) (b : Fin 4 → Bool) :
    Signs (TwoPair.reorient h f b) := by
  intro i x
  unfold TwoPair.reorient
  split <;> exact hf _ _

theorem mask_reorient (h : G) (f : Fin 4 → G → ℤ) (b : Fin 4 → Bool) (i x) :
    mask h (reorient h f b i) x = mask h (f i) x := by
  simp only [reorient, mask]
  split
  · simp [reflected,mul_comm]
  · rfl

theorem reorient_value (hf : Signs f) (h : G) (b : Fin 4 → Bool) (i x) :
    reorient h f b i x = f i x * toggle (b i) (mask h (f i) x) := by
  unfold reorient toggle
  split
  · rw [mask,← mul_assoc,IsSign.sq (hf i x),one_mul]
    rfl
  · rw [mul_one]

private theorem toggle_pair (a b : Bool) {x : ℤ} (hx : IsSign x) :
    toggle a x * toggle b x = toggle (a ^^ b) x := by
  cases a <;> cases b <;> simp [toggle,hx.sq]

variable [Fintype G]

theorem Hyp.reorient (hf : Hyp h f) (b : Fin 4 → Bool) : Hyp h (TwoPair.reorient h f b) := by
  refine ⟨Signs.reorient hf.sign h b,?_,?_⟩
  · intro d hd
    rw [← hf.zero d hd]
    apply Fintype.sum_congr
    intro i
    unfold TwoPair.reorient
    split
    · exact corr_reflected _ _ _ _
    · rfl
  · intro i j hij x
    exact (mask_reorient _ _ _ i _).trans ((hf.masks i j hij x).trans
      (mask_reorient _ _ _ j _).symm)

theorem reorient_four (hf : Hyp h f) (b : Fin 4 → Bool) (x : G) :
    four (reorient h f b) x = four f x *
      (toggle (b 0 ^^ b 1) (mask h (f 0) x) * toggle (b 2 ^^ b 3) (mask h (f 2) x)) := by
  have h₁ : mask h (f 1) x = mask h (f 0) x := hf.masks 1 0 (by decide) x
  have h₃ : mask h (f 3) x = mask h (f 2) x := hf.masks 3 2 (by decide) x
  simp only [four, reorient_value hf.sign,h₁,h₃]
  rw [← toggle_pair _ _ (Signs.mask hf.sign h 0 x),
      ← toggle_pair _ _ (Signs.mask hf.sign h 2 x)]
  ring

theorem reversible_iff (hf : Hyp h f) :
    Reversible h f ↔ ∃ b, CommonCut (reorient h f b) := by
  have e (b : Fin 4 → Bool) : CommonCut (reorient h f b) ↔
      ∀ x, four f x =
        toggle (b 0 ^^ b 1) (mask h (f 0) x) * toggle (b 2 ^^ b 3) (mask h (f 2) x) := by
    rw [common_iff_four (hf.reorient b).sign]
    apply forall_congr'
    intro x
    rw [reorient_four hf, (Signs.four hf.sign x).mul_iff]
  constructor
  · rintro ⟨b,c,u⟩
    refine ⟨![b,false,c,false], (e _).mpr ?_⟩
    simpa using u
  · rintro ⟨b,hb⟩
    exact ⟨_,_, (e b).mp hb⟩

theorem Reversible.input (hf : Hyp h f) (he : Reversible h f) :
    ∃ v : Fin 4 → G → ℤ, Hyp h v ∧ CommonCut v ∧ ∀ i, mask h (v i) = mask h (f i) := by
  obtain ⟨b,hb⟩ := (reversible_iff hf).mp he
  exact ⟨_, hf.reorient b,hb,fun i => funext (mask_reorient h f b i)⟩

theorem reversible_order [Fintype H] {g : Fin 4 → H → ℤ} {k : H}
    (hg : Hyp k g) (hf : Hyp h f) (he : Reversible h f) :
    HasHadamard (4 * (Fintype.card H * Fintype.card G)) := by
  obtain ⟨_,hv,hc,_⟩ := he.input hf
  exact product_order hg hv hc

end TwoPair
