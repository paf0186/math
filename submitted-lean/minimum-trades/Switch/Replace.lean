module

public import Switch.Phase

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


theorem gram_swap (H : MatC n) (i j s) : gram H i j s = conj (gram H j i s) := by
  simp [gram,map_sum,mul_comm]

theorem Paint.same_gram (i j) (S : Finset (Fin n))
    (rest : ∀ p ∉ S, H i p = Y i p ∧ H j p = Y j p)
    (e : gram Y i j S = gram H i j S) : gram Y i j univ = gram H i j univ := by
  rw [← sub_eq_zero,gram,gram,← sum_sub_distrib] at e ⊢
  rw [← e]
  symm
  exact sum_subset (subset_univ _) fun p _ hp => by rw [(rest p hp).1,(rest p hp).2,sub_self]

theorem Paint.offR (a : Paint H Y R C z) (hi : i ∉ R.all) (p) : Y i p = H i p :=
  a.outside (by rintro ⟨_,h,_⟩; exact hi (Groups.mem h))
theorem Paint.offC (a : Paint H Y R C z) (hp : p ∉ C.all) (i) : Y i p = H i p :=
  a.outside (by rintro ⟨_,_,h⟩; exact hp (Groups.mem h))

theorem Paint.mixed (a : Paint H Y R C z) (b : Blocks H R C r c B)
    (h : W H w) (weight : l * R.size * C.size = w)
    (hi : i ∈ R.sets t) (hj : j ∉ R.all) : gram Y i j univ = gram H i j univ := by
  apply Paint.same_gram i j (C.sets t)
  · intro p hp
    exact ⟨(a.outside (by
      rintro ⟨u,hu,hp'⟩
      exact hp ((R.uniq hu hi) ▸ hp'))).symm,(a.offR hj p).symm⟩
  · have e : gram Y i j (C.sets t) = z t * gram H i j (C.sets t) := by
      rw [gram,gram,mul_sum]
      exact sum_congr rfl fun p hp => by rw [a.inside hi hp,a.offR hj,mul_assoc]
    rw [e,b.outside h weight hi hj, mul_zero]

theorem Paint.weighing (a : Paint H Y R C z) (b : Blocks H R C r c B)
    (h : W H w) (weight : l * R.size * C.size = w) (d : ∀ t, B t t = 1)
    (unit : ∀ t, U (z t)) (phase : Phase B z) : W Y w := by
  have v := a.blocks b d unit
  refine ⟨h.pos,?_,?_⟩
  · intro i p
    by_cases atp : At R C i p
    · obtain ⟨t,hi,hp⟩ := atp
      exact .inr (v.unit hi hp)
    · rw [a.outside atp]
      exact h.entry i p
  intro i j
  rw [← h.orth]
  by_cases hi : i ∈ R.all
  · obtain ⟨t,_,hi⟩ := mem_biUnion.mp hi
    by_cases hj : j ∈ R.all
    · obtain ⟨u,_,hj⟩ := mem_biUnion.mp hj
      refine Paint.same_gram i j C.all
        (fun p hp => ⟨(a.offC hp i).symm,(a.offC hp j).symm⟩) ?_
      rw [v.sum hi hj,b.sum hi hj,(phase_iff b.entry d unit).mp phase t u]
    · exact a.mixed b h weight hi hj
  · by_cases hj : j ∈ R.all
    · obtain ⟨u,_,hj⟩ := mem_biUnion.mp hj
      rw [gram_swap,gram_swap H,a.mixed b h weight hj hi]
    · simp [gram,a.offR hi,a.offR hj]

theorem Paint.distance (a : Paint H Y R C z) (b : Blocks H R C r c B) (nz : ∀ t, z t ≠ 1) :
    Weighing.distance H Y = l * R.size * C.size := by
  have eq (t) (i) (hi : i ∈ R.sets t) : changes H Y i = C.sets t := by
    ext p
    rw [change]
    constructor
    · intro ne
      by_contra bad
      exact ne (a.outside (by
        rintro ⟨u,hu,hp⟩
        exact bad ((R.uniq hu hi) ▸ hp))).symm
    · intro hp e
      rw [a.inside hi hp] at e
      exact nz t (mul_right_cancel₀ (b.unit hi hp).ne (e.symm.trans (one_mul _).symm))
  have count (i) (hi : i ∈ R.all) : (changes H Y i).card = C.size := by
    obtain ⟨t,_,hi⟩ := mem_biUnion.mp hi
    rw [eq t i hi,C.card]
  have sub : ∑ i ∈ R.all, (changes H Y i).card = Weighing.distance H Y :=
    sum_subset (subset_univ _) (fun i _ hi => by simp [changes,a.offR hi])
  rw [← sub,sum_congr rfl count,sum_const,smul_eq_mul,R.total]
end

end Switch.Weighing
