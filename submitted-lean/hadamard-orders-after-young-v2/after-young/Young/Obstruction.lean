import Mathlib.NumberTheory.LSeries.PrimesInAP

open Finset
namespace Young

private theorem extendResidue {M b : ℕ} (hm : 0 < M) (hb : b.Coprime M)
    (a r B : ℕ) (hr : 0 < r) :
    ∃ q c : ℕ, q.Prime ∧ B < q ∧ c.Coprime (M*q) ∧ c ≡ b [MOD M] ∧ 2^a*c ≡ r [MOD q] := by
  obtain ⟨q,hu,hq⟩ := Nat.exists_infinite_primes (M+r+B+3)
  have cop (x : ℕ) (pos : 0 < x) (lt : x < q) : x.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr fun d => (not_le_of_gt lt) (Nat.le_of_dvd pos d)).symm
  have odd := (cop 2 (by decide) (by omega)).symm.pow_right a
  let f (i : Fin q) : Fin q := ⟨(2^a*i.val)%q,Nat.mod_lt _ hq.pos⟩
  have inj : Function.Injective f := by
    intro x y he
    have eq : 2^a*x.val ≡ 2^a*y.val [MOD q] := congrArg Fin.val he
    have e := Nat.ModEq.cancel_left_of_coprime odd.gcd_eq_one eq
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using e)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨r%q,Nat.mod_lt _ hq.pos⟩
  have ri : 2^a*i.val ≡ r [MOD q] := congrArg Fin.val hi
  obtain ⟨c,cm,cq⟩ := Nat.chineseRemainder (cop M hm (by omega)) b i.val
  have cr := (cq.mul_left (2^a)).trans ri
  have copM : c.Coprime M := cm.gcd_eq.trans hb.gcd_eq_one
  have copQ : (2^a*c).Coprime q := cr.gcd_eq.trans (cop r hr (by omega)).gcd_eq_one
  exact ⟨q,c,hq,by omega,copM.mul_right (copQ.of_dvd_left (dvd_mul_left _ _)),cm,cr⟩

private def Excluded (B a r P : ℕ) : Prop :=
  ∀ l, 0 < l → l ≤ B → ∀ q : ℕ, q.Prime → ∀ e : ℕ, 2^a*P-r ≠ l*q^e

private theorem residueClass (B : ℕ) (T : Finset (ℕ × ℕ))
    (hr : ∀ z ∈ T, 0 < z.2 ∧ z.2 ≤ B) :
    ∃ M b : ℕ, 0 < M ∧ b.Coprime M ∧ ∀ P > B, P ≡ b [MOD M] →
      ∀ z ∈ T, Excluded B z.1 z.2 P := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,1,by simp,by simp,by simp⟩
  | @insert z T _ ih =>
    obtain ⟨M,b,hm,hb,old⟩ := ih (fun x hx => hr x (mem_insert_of_mem hx))
    obtain ⟨pos,le⟩ := hr z (mem_insert_self ..)
    obtain ⟨p,c,hp,bp,hc,cm,pc⟩ := extendResidue hm hb z.1 z.2 B pos
    obtain ⟨s,d,hs,ps,hd,dc,sd⟩ := extendResidue (Nat.mul_pos hm hp.pos) hc z.1 z.2 p pos
    refine ⟨_,d,Nat.mul_pos (Nat.mul_pos hm hp.pos) hs.pos,hd,?_⟩
    intro P large eq x hx
    have mc := (eq.of_dvd (dvd_mul_right _ s)).trans dc
    rcases mem_insert.mp hx with rfl|mem
    · intro l hl bl q hq e bad
      have order : x.2 ≤ 2^x.1*P := le.trans (large.le.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      have force (t : ℕ) (ht : t.Prime) (bt : B < t) (he : 2^x.1*P ≡ x.2 [MOD t]) : t = q := by
        have div := (Nat.modEq_iff_dvd' order).mp he.symm
        rw [bad] at div
        rcases ht.dvd_mul.mp div with h|h
        · exact False.elim (by have := Nat.le_of_dvd hl h; omega)
        exact (Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow h)
      have a := force p hp bp (((mc.of_dvd (dvd_mul_left p M)).mul_left _).trans pc)
      have b' := force s hs (bp.trans ps) (((eq.of_dvd (dvd_mul_left s (M*p))).mul_left _).trans sd)
      omega
    · exact old P large ((mc.of_dvd (dvd_mul_right M p)).trans cm) x mem

/-- No bounded list of shifts, dyadic multipliers and cofactors can cover all primes. -/
theorem finiteTemplateObstruction (B N : ℕ) :
    ∃ P > N, Nat.Prime P ∧ B < P ∧ ∀ a ≤ B, ∀ r, 0 < r → r ≤ B →
      ∀ l, 0 < l → l ≤ B → ∀ q : ℕ, q.Prime → ∀ e : ℕ, 2^a*P-r ≠ l*q^e := by
  obtain ⟨M,b,hm,hb,avoid⟩ := residueClass B (range (B+1) ×ˢ Icc 1 B)
    (fun _ hz => mem_Icc.mp (mem_product.mp hz).2)
  obtain ⟨P,gt,hp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max N B) hm.ne' hb
  refine ⟨P,by omega,hp,by omega,?_⟩
  intro a ha r hr br
  exact avoid P (by omega) cong (a,r) (mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
    mem_Icc.mpr ⟨hr,br⟩⟩)
end Young
