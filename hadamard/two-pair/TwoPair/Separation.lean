module

public import TwoPair.Sums
import Mathlib.Tactic.Linarith

/-!
# Strict separation in the common multiplier class at 19

A single multiplier of order three suffices. The obstruction permits any
one shared reflection and arbitrary whole-word signs. The witness also
resists attempts to align three masks by separate translations.
-/

@[expose] public section

namespace TwoPair

variable {G : Type} [AddCommGroup G]

/-- Symmetry about h and invariance under a multiplier imply invariance
under translation by the difference of the two reflection parameters. -/
theorem move_centre {w : G → ℤ} {h : G} (μ : G → G)
    (hsub : ∀ x y, μ (x-y) = μ x - μ y) (honto : Function.Surjective μ)
    (hi : ∀ x, w (μ x) = w x) (hr : ∀ x, w (h-x) = w x)
    (hc : ∃ n : ℕ, n • (μ h - h) = -h) :
    ∀ x, w (0-x) = w x := by
  have hs (x : G) : w (μ h - x) = w x := by
    obtain ⟨y,rfl⟩ := honto x
    rw [← hsub,hi,hr,hi]
  have ht (x : G) : w (μ h - h + x) = w x := by
    rw [show μ h - h + x = μ h - (h-x) by abel,hs,hr]
  have hu (n : ℕ) (x : G) : w (n • (μ h-h) + x) = w x := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,add_comm (_ • _),add_assoc,ht,ih]
  obtain ⟨n,hn⟩ := hc
  intro x
  rw [show 0-x = n • (μ h-h) + (h-x) by rw [hn]; abel,hu,hr]

namespace Nineteen

abbrev C := ZMod 19
abbrev K := Multiplicative (ZMod 3)

def act (k : K) (x : C) := (7:C)^k.toAdd.val * x

local instance : MulAction K C where
  smul := act
  one_smul := by change ∀ x, act 1 x = x; decide +kernel
  mul_smul := by change ∀ a b x, act (a*b) x = act a (act b x); decide +kernel

theorem free : ∀ x : C, x ≠ 0 → Function.Injective (fun k : K => k • x) := by
  unfold Function.Injective
  decide +kernel

def Invariant (f : Fin 4 → C → ℤ) := ∀ i x, f i (7*x) = f i x

theorem action {f : Fin 4 → C → ℤ} (h : Invariant f) (i : Fin 4) (a : K) (x : C) :
    f i (a • x) = f i x := by
  change f i ((7:C)^a.toAdd.val * x) = _
  generalize a.toAdd.val = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,h,ih]

theorem mask_origin {f : Fin 4 → C → ℤ} (hs : Signs f) (hi : Invariant f) {h : C}
    {i j : Fin 4} (hm : ∀ x, mask h (f i) x = mask h (f j) x) (x : C) :
    mask 0 (f i) x = mask 0 (f j) x := by
  let w y := f i y * f j y
  have hw (y : C) : w (h-y) = w y :=
    ((masks_iff (hs i _) (hs j _) (hs i _) (hs j _)).mp (hm y)).symm
  have onto : Function.Surjective (fun y : C => 7*y) := by
    intro y
    exact ⟨11*y,by dsimp only; rw [← mul_assoc,show (7:C)*11=1 by decide,one_mul]⟩
  have shift : (3 : ℕ) • (7*h-h) = -h := by
    rw [nsmul_eq_mul,show 7*h-h=(7-1)*h by ring,← mul_assoc,
      show ((3:ℕ):C)*(7-1) = -1 by decide,neg_one_mul]
  have eq := move_centre (fun y => 7*y) (fun _ _ => mul_sub _ _ _) onto
    (fun y => by simp [w,hi i y,hi j y]) hw ⟨3,shift⟩ x
  exact (masks_iff (hs i _) (hs j _) (hs i _) (hs j _)).mpr eq.symm

private theorem sums_impossible (s : Fin 4 → ℤ) (hn : norm4 s = 76)
    (h6 : ∀ i, 6 ∣ s i-1) (h12 : ∀ i, 12 ∣ s i - s 0) : False := by
  have le (i : Fin 4) : s i * s i ≤ 76 := by
    rw [← hn]
    exact Finset.single_le_sum (f := fun j => s j * s j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hb (i : Fin 4) : -8 ≤ s i ∧ s i ≤ 8 := by
    have hi := le i
    constructor
    · by_contra! h
      have : s i ≤ -9 := by omega
      nlinarith
    · by_contra! h
      have : 9 ≤ s i := by omega
      nlinarith
  rw [norm4,Fin.sum_univ_four] at hn
  by_cases h : s 0 = 1
  · have ha (i : Fin 4) : s i = 1 := by have := hb i; have := h12 i; omega
    rw [ha,ha,ha,ha] at hn
    omega
  · have ha (i : Fin 4) : 25 ≤ s i * s i := by
      have hi : s i = -5 ∨ s i = 7 := by
        have := hb i
        have := hb 0
        have := h12 i
        have := h6 0
        omega
      rcases hi with e | e <;> rw [e] <;> decide
    have := ha 0
    have := ha 1
    have := ha 2
    have := ha 3
    omega

/-- No complementary invariant quadruple admits a common mask at any centre. -/
theorem no_common {f : Fin 4 → C → ℤ} (hf : Complementary f) (hi : Invariant f) (h : C)
    (hm : ∀ i x, mask h (f i) x = mask h (f 0) x) : False := by
  let g := normalize 0 f
  have hs : Signs g := hf.sign.normalize 0
  have hg : Complementary g :=
    ⟨hs,fun d hd => (normalize_total hf.sign 0 d).trans (hf.zero d hd)⟩
  have hu : Invariant g := by intro i x; simp [g,normalize,hi i x]
  have hz : ∀ i, g i 0 = 1 := normalize_origin hf.sign _
  have hw : WeightsBy 3 g := by
    have hc : Fintype.card K = 3 := by decide
    exact hc ▸ multiplier_weights hz free (action hu)
  apply sums_impossible (sums g)
  · rw [hg.norm,ZMod.card]
    decide
  · intro i
    rw [hs.sums,ZMod.card]
    have := hw i
    norm_num at *
    omega
  · intro i
    have e (x : C) : mask 0 (g i) x = mask 0 (g 0) x := by
      unfold g
      rw [normalize_mask hf.sign,normalize_mask hf.sign,zero_add,add_zero]
      exact mask_origin hf.sign hi (hm i) _
    exact sums_matched (d:=3) (by rw [ZMod.card]; exact ⟨9,rfl⟩) ⟨1,rfl⟩ hs hz hw e

def negatives (i : Fin 4) : List C :=
  match i.val with
  | 0 => [1,2,3,7,8,10,11,12,13,14,15,18]
  | 1 => [2,3,10,13,14,15]
  | 2 => [4,6,8,9,10,12,13,15,18]
  | _ => [2,3,5,8,12,14,16,17,18]

def witness (i : Fin 4) (x : C) : ℤ := if x ∈ negatives i then -1 else 1

set_option maxHeartbeats 3000000 in
theorem exists_paired : Invariant witness ∧ Hyp 0 witness := by
  constructor
  · unfold Invariant; decide +kernel
  · constructor <;> decide +kernel

def profile (i : Fin 4) (z x : C) := witness i (z+x) * witness i (z-x)

set_option maxHeartbeats 4000000 in
theorem no_triple : ∀ (i j k : Fin 4), i ≠ j → i ≠ k → j ≠ k →
    ∀ (a b : C), (∀ x, profile i a x = profile j b x) →
    ∀ (c : C), ¬ (∀ x, profile i a x = profile k c x) := by
  decide +kernel

end Nineteen
end TwoPair
