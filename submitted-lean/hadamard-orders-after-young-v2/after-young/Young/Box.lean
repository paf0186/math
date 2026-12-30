import Young.Reduction
open Finset
namespace Young

def small (Y : ℕ) := ((Icc Y (2*Y)) ×ˢ (Icc (2*Y) (3*Y))).filter fun z =>
  Odd z.1 ∧ Odd z.2 ∧ (2*z.1-1).Prime ∧ (2*z.2-1).Prime ∧ (2*(z.1+2*z.2)-1).Prime

def progress (Q M a : ℕ) :=
  (Icc Q (2*Q)).filter fun q => q.Prime ∧ q ≡ a [MOD M]

def choices (Q M : ℕ) (z : ℕ × ℕ) :=
  (Icc Q (2*Q)).filter fun q => q.Prime ∧ q*(z.1+2*z.2)+2*z.2 ≡ z.1 [MOD M]

def assemble (z : (_i : ℕ × ℕ) × ℕ) : Triple := ⟨z.1.1,z.1.2,z.2⟩

def box (Y Q l : ℕ) := ((small Y).sigma (fun z => choices Q (2*2^l) z)).image assemble

theorem choices_progress {u v : ℕ} (hu : Odd u) (Q l : ℕ) :
    ∃ a < 2*2^l, Odd a ∧ choices Q (2*2^l) (u,v) = progress Q (2*2^l) a := by
  let M := 2*2^l
  let L := u+2*v
  have hm : 0 < M := by unfold M; positivity
  have co : M.Coprime L := by
    have c := Nat.coprime_two_left.mpr (hu.add_even (even_two_mul v))
    exact c.mul_left (c.pow_left l)
  let f (a : Fin M) : Fin M := ⟨(a.val*L+2*v)%M, Nat.mod_lt _ hm⟩
  have inj : Function.Injective f := by
    intro a b eq
    have mod : a.val*L+2*v ≡ b.val*L+2*v [MOD M] := congrArg Fin.val eq
    have e := Nat.ModEq.cancel_right_of_coprime co.gcd_eq_one
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) mod)
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using e)
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj ⟨u%M,Nat.mod_lt _ hm⟩
  have res : a.val*L+2*v ≡ u [MOD M] := congrArg Fin.val ha
  refine ⟨a.val,a.isLt,?_,?_⟩
  · have r := res.of_dvd (show 2 ∣ M from dvd_mul_right _ _)
    rw [Nat.odd_iff] at hu ⊢
    simpa [Nat.ModEq, L, Nat.add_mod, Nat.mul_mod, hu] using r
  · ext q
    simp only [choices, progress, mem_filter]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun e => Nat.ModEq.cancel_right_of_coprime co.gcd_eq_one
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (e.trans res.symm)),
      fun e => ((e.mul_right L).add_right _).trans res⟩

theorem firstMoment {Y Q l : ℕ} {A B : ℝ} (ha : A ≤ (small Y).card) (hb : 0 ≤ B)
    (sw : ∀ a < 2*2^l, Odd a → B ≤ (progress Q (2*2^l) a).card) :
    A*B ≤ (box Y Q l).card := by
  have inj : Function.Injective assemble := by
    rintro ⟨⟨u,v⟩,q⟩ ⟨⟨a,b⟩,r⟩ eq
    simpa [assemble, and_assoc] using eq
  rw [box, card_image_of_injective _ inj, card_sigma, Nat.cast_sum]
  apply (mul_le_mul_of_nonneg_right ha hb).trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  rintro ⟨u,v⟩ h
  obtain ⟨a,le,odd,eq⟩ := choices_progress (v := v) (mem_filter.mp h).2.1 Q l
  rw [eq]
  exact sw a le odd

theorem boxFacts {Y Q l : ℕ} (big : 8*Y < Q) {t : Triple} (ht : t ∈ box Y Q l) :
    t.Valid (2^l) ∧ t.value ≤ 16*Q*Y+6*Y ∧ t.width ≤ 48*Y^2 := by
  obtain ⟨⟨⟨u,v⟩,q⟩,hz,rfl⟩ := mem_image.mp ht
  simp only [mem_sigma, small, choices, mem_product, mem_Icc, mem_filter] at hz
  obtain ⟨⟨⟨⟨ul,uh⟩,vl,vh⟩,ou,ov,pu,pv,pl⟩,⟨ql,qh⟩,pq,res⟩ := hz
  have up := ou.pos
  have low := Nat.le_mul_of_pos_left (u+2*v) pq.pos
  have valid : Triple.Valid ⟨u,v,q⟩ (2^l) :=
    ⟨ou,ov,pq.odd_of_ne_two (by omega),by dsimp; omega,pu,pv,pl,pq,
      by simp only [Triple.L]; omega,
      (Nat.modEq_iff_dvd' (show u ≤ q*(u+2*v)+2*v by omega)).mp res.symm⟩
  refine ⟨valid,?_,valid.widthBound uh vh⟩
  have le := Nat.mul_le_mul qh (show u+2*v ≤ 8*Y by omega)
  simp only [assemble, Triple.value, Triple.L]
  rw [show 16*Q*Y = 2*Q*(8*Y) by ring]
  omega
end Young
