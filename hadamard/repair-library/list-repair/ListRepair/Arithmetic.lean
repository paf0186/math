import ListRepair.Listing

/-! Common denominators and integer sizes in the localization tests. -/
open Finset Matrix
noncomputable section
namespace ListRepair

/-- An integer numerator bounded by M over a positive denominator d. -/
def FractionBound (d M : ℕ) (x : ℚ) : Prop :=
  0 < d ∧ ∃ z : ℤ, (z : ℚ) = d * x ∧ |(z : ℚ)| ≤ M

namespace FractionBound

variable {d e M N : ℕ} {x y : ℚ}

theorem compare (hx : FractionBound d M x) (hy : FractionBound e N y) :
    ∃ a b : ℤ, (a:ℚ) = d * x ∧ (b:ℚ) = e * y ∧
      |a * e| ≤ (M:ℤ) * e ∧ |b * d| ≤ (N:ℤ) * d ∧
      (x ≤ y ↔ a * e ≤ b * d) ∧ (x < y ↔ a * e < b * d) := by
  obtain ⟨hd,a,ha,hm⟩ := hx
  obtain ⟨he,b,hb,hn⟩ := hy
  have hp : 0 < (d:ℚ) * e := by positivity
  refine ⟨a,b,ha,hb,?_,?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg e)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg d)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  · have h : x ≤ y ↔ (a:ℚ) * e ≤ (b:ℚ) * d := by
      rw [ha,hb,show (d:ℚ)*x*e = d*e*x by ring,show (e:ℚ)*y*d = d*e*y by ring,
        mul_le_mul_iff_right₀ hp]
    exact_mod_cast h
  · have h : x < y ↔ (a:ℚ) * e < (b:ℚ) * d := by
      rw [ha,hb,show (d:ℚ)*x*e = d*e*x by ring,show (e:ℚ)*y*d = d*e*y by ring,
        mul_lt_mul_iff_right₀ hp]
    exact_mod_cast h

theorem nat {a : ℕ} (ha : a ≤ M) : FractionBound 1 M a :=
  ⟨by decide,a,by simp,by simpa using ha⟩

theorem sign (h : x = 1 ∨ x = -1) : FractionBound 1 1 x := by
  rcases h with rfl|rfl
  · exact ⟨by decide,1,by norm_num,by norm_num⟩
  · exact ⟨by decide,-1,by norm_num,by norm_num⟩

theorem ofIndicator (P : Prop) : FractionBound 1 1 (indicator P) := by
  classical
  by_cases h : P
  · simpa [indicator,h] using nat (le_refl 1)
  · simpa [indicator,h] using nat (show 0 ≤ 1 by decide)

theorem mul (hx : FractionBound d M x) (hy : FractionBound e N y) :
    FractionBound (d*e) (M*N) (x*y) := by
  obtain ⟨hd,a,ha,hm⟩ := hx
  obtain ⟨he,b,hb,hn⟩ := hy
  refine ⟨Nat.mul_pos hd he,a*b,?_,?_⟩
  · push_cast
    rw [ha,hb]
    ring
  · push_cast
    rw [abs_mul]
    exact mul_le_mul hm hn (abs_nonneg _) (by positivity)

theorem sub (hx : FractionBound d M x) (hy : FractionBound d N y) :
    FractionBound d (M+N) (x-y) := by
  obtain ⟨hd,a,ha,hm⟩ := hx
  obtain ⟨_,b,hb,hn⟩ := hy
  refine ⟨hd,a-b,by push_cast; rw [ha,hb,mul_sub],?_⟩
  push_cast
  exact (abs_sub _ _).trans (add_le_add hm hn)

theorem divide (hx : FractionBound d M x) (he : 0 < e) :
    FractionBound (d*e) M (x / e) := by
  obtain ⟨hd,a,ha,hm⟩ := hx
  refine ⟨Nat.mul_pos hd he,a,?_,hm⟩
  rw [ha,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem scale (hx : FractionBound d M x) (he : 0 < e) :
    FractionBound (e*d) (e*M) x := by
  obtain ⟨hd,a,ha,hm⟩ := hx
  refine ⟨Nat.mul_pos he hd,e*a,?_,?_⟩
  · push_cast
    rw [ha,mul_assoc]
  · push_cast
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg e)]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem sum {I : Type*} [Fintype I] (hd : 0 < d) {f : I → ℚ}
    (hf : ∀ i, FractionBound d M (f i)) :
    FractionBound d (Fintype.card I*M) (∑ i, f i) := by
  choose z hz hm using fun i => (hf i).2
  refine ⟨hd,∑ i, z i,?_,?_⟩
  · simp [hz,Finset.mul_sum]
  · rw [Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => hm i)

theorem mono (hx : FractionBound d M x) (hm : M ≤ N) : FractionBound d N x := by
  obtain ⟨hd,a,ha,h⟩ := hx
  exact ⟨hd,a,ha,h.trans (by exact_mod_cast hm)⟩

theorem maximum (hx : FractionBound d M x) (hy : FractionBound d N y) :
    FractionBound d (M+N) (max x y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact hy.mono (Nat.le_add_left _ _)
  · rw [max_eq_left h]
    exact hx.mono (Nat.le_add_right _ _)

theorem absolute (hx : FractionBound d M x) : FractionBound d M |x| := by
  obtain ⟨hd,a,ha,h⟩ := hx
  exact ⟨hd,|a|,by rw [Int.cast_abs,ha,abs_mul,abs_of_nonneg (Nat.cast_nonneg d)],
    by simpa using h⟩

end FractionBound
end ListRepair
