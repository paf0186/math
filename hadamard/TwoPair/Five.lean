module

public import TwoPair.Product
public import Mathlib.Data.ZMod.Basic

/-!
# A fivefold lift that keeps the two pairs

The map is simple substitution of signed words. Two alternating cross-correlation
identities are necessary and sufficient for the off-axis terms to disappear.
Symmetric inputs automatically satisfy both.
-/

@[expose] public section

namespace TwoPair

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

namespace Five

abbrev C := ZMod 5

def column (f : Fin 4 → G → ℤ) (b : C) : Fin 4 → G → ℤ :=
  if b = 0 then f else
  if b = 1 then ![ f 2, -f 3,  f 3, -f 2] else
  if b = 2 then ![ f 1, -f 0, -f 1, -f 0] else
  if b = 3 then ![ f 1, -f 0,  f 1,  f 0] else
                ![-f 2,  f 3,  f 3, -f 2]

def lift (f : Fin 4 → G → ℤ) (i : Fin 4) (p : C × G) := column f p.1 i p.2

private theorem cases5 : ∀ b : C, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by decide

private theorem sum5 (w : C → ℤ) : ∑ b, w b = w 0 + w 1 + w 2 + w 3 + w 4 := by
  rw [show (Finset.univ : Finset C) = {0,1,2,3,4} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

variable {f : Fin 4 → G → ℤ} {h : G}

omit [AddCommGroup G] in
theorem sign (hs : Signs f) : Signs (lift f) := by
  rintro i ⟨b,x⟩
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have s (j) : IsSign (f j x) := hs j x
  rcases cases5 b with rfl|rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl|rfl <;>
    first | exact s 0 | exact s 1 | exact s 2 | exact s 3
          | exact (s 0).neg | exact (s 1).neg | exact (s 2).neg | exact (s 3).neg

variable [Fintype G]

def alt (f : Fin 4 → G → ℤ) (i j : Fin 4) (d : G) :=
  corr (f i) (f j) d - corr (f j) (f i) d

def Balanced (f : Fin 4 → G → ℤ) : Prop :=
  ∀ d, alt f 0 3 d + alt f 1 2 d = 0 ∧ alt f 0 2 d = alt f 1 3 d

private theorem expand (f : Fin 4 → G → ℤ) (b : C) (d : G) :
    total (lift f) (b,d) = ∑ t : C, ∑ i, corr (column f t i) (column f (t+b) i) d := by
  simp only [total, corr, lift, Fintype.sum_prod_type, Prod.fst_add, Prod.snd_add]
  rw [Finset.sum_comm]

private theorem neg_left (a b : G → ℤ) (d : G) : corr (-a) b d = -corr a b d := by
  simp [corr, neg_mul, Finset.sum_neg_distrib]

private theorem neg_right (a b : G → ℤ) (d : G) : corr a (-b) d = -corr a b d := by
  simp [corr, mul_neg, Finset.sum_neg_distrib]

set_option maxHeartbeats 1250000 in
theorem formula (f : Fin 4 → G → ℤ) (b : C) (d : G) :
    total (lift f) (b,d) =
      if b = 0 then 5 * total f d else
      if b = 1 then -(alt f 0 3 d + alt f 1 2 d) else
      if b = 2 then alt f 0 2 d - alt f 1 3 d else
      if b = 3 then -(alt f 0 2 d - alt f 1 3 d) else alt f 0 3 d + alt f 1 2 d := by
  rw [expand, sum5]
  rcases cases5 b with rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [Fin.sum_univ_four, total, alt, column, neg_left, neg_right] <;> ring

theorem masks (hf : Hyp h f) (i j : Fin 4) (hij : i.val / 2 = j.val / 2)
    (p : C × G) :
    lift f i p * lift f i ((0,h)-p) = lift f j p * lift f j ((0,h)-p) := by
  obtain ⟨b,x⟩ := p
  have a := hf.masks 0 1 (by decide) x
  have c := hf.masks 2 3 (by decide) x
  have e : i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by omega
  rcases e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  all_goals
    rcases cases5 b with rfl|rfl|rfl|rfl|rfl <;> simp +decide [lift, column, a, c]

theorem paired (hf : Hyp h f) (hb : Balanced f) : Hyp (0,h) (lift f) := by
  refine ⟨sign hf.sign,?_,masks hf⟩
  rintro ⟨b,d⟩ he
  change total (lift f) (b,d) = 0
  rw [formula]
  by_cases h₀ : b = 0
  · have hd : d ≠ 0 := fun hd => he (Prod.ext h₀ hd)
    rw [ite_eq_left h₀, hf.complementary.zero _ hd, mul_zero]
  · simp [h₀,(hb d).1,(hb d).2]

theorem iff_balanced (hf : Hyp h f) : Hyp (0,h) (lift f) ↔ Balanced f := by
  refine ⟨fun ha d => ?_, paired hf⟩
  have h₁ := ha.complementary.zero (1,d) (fun e => absurd (congrArg Prod.fst e) (by change (1:C) ≠ 0; decide))
  have h₂ := ha.complementary.zero (2,d) (fun e => absurd (congrArg Prod.fst e) (by change (2:C) ≠ 0; decide))
  simp +decide [formula] at h₁ h₂
  exact ⟨by omega,sub_eq_zero.mp h₂⟩

theorem balanced_of_symmetric (h : G) (hs : ∀ i, reflected h (f i) = f i) : Balanced f := by
  have he (i j d) : alt f i j d = 0 := by
    have hc := corr_reflected (f i) (f j) h d
    rw [hs,hs] at hc
    exact sub_eq_zero.mpr hc
  intro d
  simp [he]

theorem of_symmetric (hf : Complementary f) (hs : ∀ i, reflected h (f i) = f i) :
    Hyp (0,h) (lift f) := by
  refine paired ⟨hf.sign,hf.zero,?_⟩ (balanced_of_symmetric h hs)
  intro i j _ x
  change f i x * reflected h (f i) x = f j x * reflected h (f j) x
  rw [hs, hs]
  rcases hf.sign i x with a | a <;> rcases hf.sign j x with b | b <;> rw [a,b] <;> decide

/-- The fivefold lift is itself a legal factor of the periodic Yang product. -/
theorem multiply [Fintype H] {v : Fin 4 → H → ℤ} {k : H}
    (hf : Hyp h f) (hb : Balanced f) (hv : Hyp k v) (hc : CommonCut v) :
    HasHadamard (4 * (5 * Fintype.card G * Fintype.card H)) := by
  simpa only [Fintype.card_prod, C, ZMod.card] using product_order (paired hf hb) hv hc

end Five
end TwoPair
