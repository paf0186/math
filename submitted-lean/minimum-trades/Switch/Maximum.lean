module

public import Switch.Weight

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
theorem max_sum {α : Type} (S : Finset α) (f : α → ℂ) (nz : z ≠ 0)
    (eq : ∑ t ∈ S, f t = w * z) (le : ∀ t ∈ S, normSq (f t) ≤ normSq z) :
    w ≤ S.card ∧ (S.card = w → ∀ t ∈ S, f t = z) := by
  have lt := normSq_pos.mpr nz
  have bound (t) (ht : t ∈ S) : (f t * conj z).re ≤ normSq z := by
    have := normSq_nonneg (f t - z)
    rw [normSq_sub] at this
    linarith [le t ht]
  have tot : (∑ t ∈ S, (f t * conj z).re) = w * normSq z := by
    rw [← re_sum,← sum_mul,eq,mul_assoc,mul_conj]
    simp
  have c : (∑ _t ∈ S, normSq z) = S.card * normSq z := by simp
  constructor
  · have b := sum_le_sum bound
    rw [tot,c] at b
    exact_mod_cast le_of_mul_le_mul_right b lt
  · intro e t ht
    have b := (sum_eq_sum_iff_of_le bound).mp (by rw [tot,c,e]) t ht
    apply sub_eq_zero.mp
    apply normSq_eq_zero.mp
    have := normSq_nonneg (f t - z)
    rw [normSq_sub] at this ⊢
    linarith [le t ht]

theorem scale_le (h : W H w) (x : ℂ) (j p) :
    normSq (x * H j p) ≤ normSq x := by
  rcases h.entry j p with e|e
  · simpa [e] using normSq_nonneg x
  · rw [map_mul,e.sq,mul_one]

theorem row_estimate (h : W H w) (g : W Y w) (hi : i ∈ active H Y) :
    w ≤ (active H Y).card * (changes H Y i).card ∧
    ((active H Y).card * (changes H Y i).card = w →
      ∀ j ∈ active H Y, ∃ c : ℂ, c ≠ 0 ∧ ∀ q ∈ changes H Y i,
        U (H j q) ∧ delta H Y i q = c * H j q) := by
  obtain ⟨p,hp,le⟩ := exists_max_image (changes H Y i)
    (fun q => normSq (delta H Y i q)) (act.mp hi)
  have nz := delta_ne hp
  have est := max_sum _ _ nz (restricted_project h g i p) (by
    rintro ⟨j,q⟩ he
    obtain ⟨_,hq⟩ := mem_product.mp he
    refine (scale_le h _ j p).trans ?_
    rw [map_mul,normSq_conj,← map_mul]
    exact (scale_le h _ j q).trans (le q hq))
  rw [card_product] at est
  refine ⟨est.1,fun eq j hj => ?_⟩
  have atq (q) (hq : q ∈ changes H Y i) :
      delta H Y i q * conj (H j q) * H j p = delta H Y i p :=
    est.2 eq (j,q) (mem_product.mpr ⟨hj,hq⟩)
  have unit (q) (hq : q ∈ changes H Y i) : U (H j q) := by
    apply (h.entry j q).resolve_left
    intro zero
    have e := atq q hq
    simp [zero] at e
    exact nz e.symm
  have a := unit p hp
  refine ⟨delta H Y i p * conj (H j p),mul_ne_zero nz a.bar.ne,fun q hq => ⟨unit q hq,?_⟩⟩
  rw [← atq q hq, mul_assoc (delta H Y i q * _) (H j p),show H j p * conj (H j p) = 1 from a,
    mul_one,mul_assoc,(unit q hq).cancel,mul_one]

theorem distance_active (H Y : MatC n) :
    ∑ i ∈ active H Y, (changes H Y i).card = distance H Y := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  simpa [← not_nonempty_iff_eq_empty] using hi

theorem lower (h : W H w) (g : W Y w) (ne : H ≠ Y) : w ≤ distance H Y := by
  have pos : 0 < (active H Y).card := by
    by_contra! hh
    have ee := card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    exact ne (Matrix.ext fun i p => same (H := H) (Y := Y) (j := i) (by rw [ee]; simp) p)
  have ub := sum_le_sum (s := active H Y) (fun _ hi => (row_estimate h g hi).1)
  rw [sum_const,smul_eq_mul,← mul_sum,distance_active] at ub
  exact Nat.le_of_mul_le_mul_left ub pos

theorem exact_count (h : W H w) (g : W Y w) (e : distance H Y = w) (hi : i ∈ active H Y) :
    (active H Y).card * (changes H Y i).card = w := by
  symm
  refine (sum_eq_sum_iff_of_le (s := active H Y)
    (fun _ hi => (row_estimate h g hi).1)).mp ?_ i hi
  rw [sum_const,smul_eq_mul,← mul_sum,distance_active,e]

theorem strip (h : W H w) (g : W Y w) (e : distance H Y = w)
    (hi : i ∈ active H Y) (hj : j ∈ active H Y) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ q ∈ changes H Y i, U (H j q) ∧ delta H Y i q = c * H j q :=
  (row_estimate h g hi).2 (exact_count h g e hi) j hj

theorem zeros (h : W H w) (g : W Y w) (e : distance H Y = w) (i p) :
    H i p = 0 ↔ Y i p = 0 := by
  by_cases a : H i p = Y i p
  · rw [a]
  have hp := change.mpr a
  have hq := change.mpr (Ne.symm a)
  obtain ⟨_,_,u⟩ := strip h g e (moved hp) (moved hp)
  obtain ⟨_,_,v⟩ := strip g h ((distance_swap H Y).trans e) (moved hq) (moved hq)
  exact iff_of_false (u p hp).1.ne (v p hq).1.ne
end

end Switch.Weighing
