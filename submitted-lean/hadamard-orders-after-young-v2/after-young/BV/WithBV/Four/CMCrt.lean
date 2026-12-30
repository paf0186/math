/- Source: claude-review-four, Young/Review/CMCrt.lean. -/
import WithBV.Four.CMSupport
import Mathlib.Data.ZMod.QuotientRing

/-!
# One residue class modulo `8 d` from residues modulo `8` and each `l ∈ T`
-/

open Finset
namespace Young.Review
open scoped Classical

theorem crt_class (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime ∧ l ≠ 2) (k8 : ℕ)
    (c : (l : T) → ZMod l) :
    ∃ r : ℕ, (∀ n : ℕ, n % (8 * ∏ l ∈ T, l) = r % (8 * ∏ l ∈ T, l) ↔
        (n % 8 = k8 % 8 ∧ ∀ l : T, (n : ZMod l) = c l)) ∧
      (k8 % 2 = 1 → (∀ l : T, c l ≠ 0) → Nat.Coprime r (8 * ∏ l ∈ T, l)) := by
  set a : T → ℕ := fun l => (l : ℕ)
  have cop : Pairwise (Function.onFun Nat.Coprime a) := by
    intro i j hij
    exact (Nat.coprime_primes (hT i i.2).1 (hT j j.2).1).mpr (fun h => hij (Subtype.ext h))
  have hd : ∏ i, a i = ∏ l ∈ T, l := Finset.prod_coe_sort T (fun l => l)
  set d := ∏ l ∈ T, l
  have c8 : Nat.Coprime 8 d := by
    apply Nat.Coprime.prod_right; intro l hl
    have : Nat.Coprime 2 l :=
      (Nat.coprime_primes Nat.prime_two (hT l hl).1).mpr (Ne.symm (hT l hl).2)
    exact (show (8:ℕ) = 2^3 by norm_num) ▸ Nat.Coprime.pow_left 3 this
  have d0 : 0 < d := Finset.prod_pos fun l hl => (hT l hl).1.pos
  haveI : NeZero (8 * d) := ⟨by positivity⟩
  set P : ZMod d ≃+* (Π i : T, ZMod (a i)) := (ZMod.ringEquivCongr hd).symm.trans (ZMod.prodEquivPi a cop)
  set CR := ZMod.chineseRemainder c8
  set z : ZMod (8 * d) := CR.symm ((k8 : ZMod 8), P.symm c)
  refine ⟨z.val, ?_, ?_⟩
  · intro n
    rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
    have e1 : (n : ZMod (8 * d)) = z ↔ CR (n : ZMod (8 * d)) = ((k8 : ZMod 8), P.symm c) := by
      constructor
      · intro h; rw [h]; simp [z]
      · intro h; rw [← CR.symm_apply_apply (n : ZMod (8 * d)), h]
    rw [e1, map_natCast, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast,
      ZMod.natCast_eq_natCast_iff']
    apply and_congr_right
    intro _
    constructor
    · intro h i
      have h2 := congrArg P h
      rw [RingEquiv.apply_symm_apply, map_natCast] at h2
      have := congrFun h2 i
      rw [Pi.natCast_apply] at this
      exact this
    · intro h
      rw [RingEquiv.eq_symm_apply, map_natCast]
      funext i
      rw [Pi.natCast_apply]
      exact h i
  · intro hk hc
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    have u8 : IsUnit (k8 : ZMod 8) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, show (8:ℕ) = 2^3 by norm_num]
      exact Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (by omega))
    have uc : IsUnit c := by
      rw [Pi.isUnit_iff]
      intro i
      haveI : Fact (i:ℕ).Prime := ⟨(hT i i.2).1⟩
      exact isUnit_iff_ne_zero.mpr (hc i)
    have : IsUnit (CR z) := by
      simp only [z, RingEquiv.apply_symm_apply]
      exact Prod.isUnit_iff.mpr ⟨u8, (MulEquiv.isUnit_map P.symm.toMulEquiv).mpr uc⟩
    exact (MulEquiv.isUnit_map CR.toMulEquiv).mp this

end Young.Review
