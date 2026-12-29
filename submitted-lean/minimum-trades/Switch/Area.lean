module

public import Switch.Layout

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
theorem U.one : U 1 := by simp [U]
theorem U.div (u : U z) (e : x * z = y) : x = y * conj z := by
  rw [← e,mul_assoc,show z * conj z = 1 from u,mul_one]

theorem energy (h : W H w) (v : Fin n → ℂ) :
    ∑ j, normSq (∑ q, v q * conj (H j q)) = w * ∑ p, normSq (v p) := by
  apply ofReal_injective
  rw [ofReal_sum,ofReal_mul,ofReal_natCast,ofReal_sum]
  simp_rw [← mul_conj,map_sum,map_mul,starRingEnd_self_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  conv_rhs => rw [← mul_assoc,← project h v p,sum_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem gram_energy (h : W H w) (i : Fin n) (C : Finset (Fin n))
    (u : ∀ p ∈ C, U (H i p)) :
    ∑ j, normSq (gram H i j C) = w * (C.card : ℝ) := by
  let v := fun p => if p ∈ C then H i p else 0
  have e (j) : ∑ q, v q * conj (H j q) = gram H i j C := by
    simp [v,gram,ite_mul]
  have norm (p) : normSq (v p) = if p ∈ C then 1 else 0 := by
    by_cases hp : p ∈ C
    · simp [v,hp,(u p hp).sq]
    · simp [v,hp]
  simpa only [e,norm,sum_boole,filter_mem_eq_inter,univ_inter] using energy h v

theorem area_off (h : W H w) {R C : Finset (Fin n)} (area : R.card * C.card = w)
    (hi : i ∈ R) (hj : j ∉ R)
    (flat : ∀ k ∈ R, ∃ c : ℂ, U c ∧ ∀ p ∈ C, U (H i p) ∧ H k p = c * H i p) :
    gram H i j C = 0 := by
  obtain ⟨_,_,unit⟩ := flat i hi
  have total := gram_energy h i C (fun p hp => (unit p hp).1)
  have term (k) (hk : k ∈ R) : normSq (gram H i k C) = (C.card:ℝ)^2 := by
    obtain ⟨c,hc,f⟩ := flat k hk
    have eq : gram H i k C = C.card * conj c := by
      unfold gram
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro p hp
      rw [(f p hp).2,map_mul,mul_left_comm,show H i p * conj (H i p) = 1 from (f p hp).1,
        mul_one]
    rw [eq,map_mul,normSq_conj,hc.sq,mul_one]
    simp [normSq_apply,pow_two]
  have le := sum_le_sum_of_subset_of_nonneg (f := fun k => normSq (gram H i k C))
    (subset_univ (insert j R)) (fun _ _ _ => normSq_nonneg _)
  rw [total,sum_insert hj,sum_congr rfl term,sum_const,nsmul_eq_mul,← area,Nat.cast_mul] at le
  exact normSq_eq_zero.mp (by nlinarith [normSq_nonneg (gram H i j C)])
end

end Switch.Weighing
