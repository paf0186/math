module

public import Switch.Basic

@[expose] public section
open Finset Matrix
namespace Switch
variable {n : ℕ} {H Y : Mat n} {i j : Fin n} {s : Finset (Fin n)}

theorem sign_count {f : Fin n → ℤ} (s : Finset (Fin n)) (h : ∀ k, Sign (f k)) :
    ∑ k ∈ s, f k = (s.card : ℤ) - 2 * (s.filter fun k => f k = -1).card := by
  have eq (k) : f k = 1 - 2 * (if f k = -1 then (1 : ℤ) else 0) := by
    rcases h k with he|he <;> simp [he]
  calc
    _ = ∑ k ∈ s, (1 - 2 * (if f k = -1 then (1 : ℤ) else 0)) :=
      sum_congr rfl (fun k _ => eq k)
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

theorem dot_count (h : H.IsHadamard) (i j) (s) :
    dot H i j s = (s.card : ℤ) - 2 * (s.filter fun k => H i k * H j k = -1).card :=
  sign_count s fun k => (signs h i k).mul (signs h j k)

theorem dot_le (h : H.IsHadamard) (i j) (s : Finset (Fin n)) :
    dot H i j s ^ 2 ≤ (s.card : ℤ)^2 := by
  rw [dot_count h]
  have b := card_filter_le s (fun k => H i k * H j k = -1)
  have le : ((s.filter fun k => H i k * H j k = -1).card : ℤ) ≤ s.card := by omega
  nlinarith [mul_nonneg (by positivity : (0:ℤ) ≤ (s.filter fun k => H i k * H j k = -1).card)
    (sub_nonneg.mpr le)]

def Flat (H : Mat n) (i j : Fin n) (s : Finset (Fin n)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, H i p * H j p = H i q * H j q

theorem flat_of_eq (h : H.IsHadamard) (he : dot H i j s ^ 2 = (s.card : ℤ)^2) :
    Flat H i j s := by
  rw [dot_count h] at he
  let t := s.filter fun k => H i k * H j k = -1
  have hd : (t.card : ℤ) * ((s.card:ℤ) - t.card) = 0 := by unfold t; nlinarith
  rcases mul_eq_zero.mp hd with a|a
  · have ht : t = ∅ := card_eq_zero.mp (by omega)
    have hp (p) (hps : p ∈ s) : H i p * H j p = 1 := by
      refine ((signs h i p).mul (signs h j p)).resolve_right fun hh => ?_
      have : p ∈ t := mem_filter.mpr ⟨hps, hh⟩
      simp [ht] at this
    exact fun p hps q hqs => (hp p hps).trans (hp q hqs).symm
  · have ht : t = s := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hp (p) (hps : p ∈ s) : H i p * H j p = -1 :=
      (mem_filter.mp (show p ∈ t from ht.symm ▸ hps)).2
    exact fun p hps q hqs => (hp p hps).trans (hp q hqs).symm

theorem restricted_sum (h : H.IsHadamard) (g : Y.IsHadamard) (i) :
    ∑ j ∈ rows H Y, dot H i j (dif H Y i) ^ 2 =
      (n : ℤ) * (dif H Y i).card := by
  rw [← parseval h i]
  exact sum_subset (subset_univ _) fun j _ hj => by rw [restricted h g hj]; simp

theorem row_bound (h : H.IsHadamard) (g : Y.IsHadamard) (hi : i ∈ rows H Y) :
    n ≤ (rows H Y).card * (dif H Y i).card := by
  have lt : (0 : ℤ) < (dif H Y i).card := by exact_mod_cast card_pos.mpr (mem_rows.mp hi)
  have ub := sum_le_sum (s := rows H Y) fun j _ => dot_le h i j (dif H Y i)
  rw [restricted_sum h g, sum_const, nsmul_eq_mul] at ub
  have hh : (n : ℤ) ≤ (rows H Y).card * ((dif H Y i).card : ℤ) :=
    le_of_mul_le_mul_right (by nlinarith) lt
  exact_mod_cast hh

theorem saturated (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : (rows H Y).card * (dif H Y i).card = n) (hj : j ∈ rows H Y) :
    Flat H i j (dif H Y i) := by
  apply flat_of_eq h
  refine (sum_eq_sum_iff_of_le (s := rows H Y)
    (fun k _ => dot_le h i k (dif H Y i))).mp ?_ j hj
  rw [restricted_sum h g, sum_const, nsmul_eq_mul]
  have he' : ((rows H Y).card : ℤ) * (dif H Y i).card = n := by exact_mod_cast he
  rw [← he']
  ring

theorem sum_rows (H Y : Mat n) :
    ∑ i ∈ rows H Y, (dif H Y i).card = dist H Y := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  simpa [← Finset.not_nonempty_iff_eq_empty] using hi

theorem rows_pos (hne : H ≠ Y) : 0 < (rows H Y).card := by
  by_contra! he
  have he' := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
  exact hne (Matrix.ext fun i j => (outside (H := H) (Y := Y) (i := i) (by simp [he']) j).symm)

theorem distance (h : H.IsHadamard) (g : Y.IsHadamard) (hne : H ≠ Y) :
    n ≤ dist H Y := by
  have hle := sum_le_sum (s := rows H Y) fun _ hi => row_bound h g hi
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_rows] at hle
  exact Nat.le_of_mul_le_mul_left hle (rows_pos hne)

theorem exact_row (h : H.IsHadamard) (g : Y.IsHadamard)
    (he : dist H Y = n) (hi : i ∈ rows H Y) :
    (rows H Y).card * (dif H Y i).card = n := by
  symm
  refine (sum_eq_sum_iff_of_le (s := rows H Y) (fun _ hk => row_bound h g hk)).mp ?_ i hi
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_rows, he]

end Switch
