import Young.Scalar

open Finset
namespace Young.Scalar

variable {R I J : Type*} [CommRing R] [StarRing R] [Fintype I] [Fintype J]

/-- Row `(i, a)` of the signed concatenation of the shifted words `x i j`. -/
def concat (W : J → J → R) (z : J → R) (x : I → J → R) (i : I) (a : J) : R :=
  ∑ j, W a j * z j * x i j

variable [DecidableEq J]

omit [Fintype I] in
theorem concat_row_norm (W : J → J → R) (z : J → R) (x : I → J → R)
    (hW : ∀ j k, ∑ a, W a j * star (W a k) = if j = k then (Fintype.card J : R) else 0)
    (hz : ∀ j, z j * star (z j) = 1) (i : I) :
    ∑ a, concat W z x i a * star (concat W z x i a) =
      (Fintype.card J : R) * ∑ j, x i j * star (x i j) := by
  calc
    _ = ∑ a, ∑ j, ∑ k, (W a j * star (W a k)) *
          ((z j * x i j) * star (z k * x i k)) := by
      simp only [concat, star_sum, sum_mul_sum, star_mul']
      refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ j, ∑ k, (∑ a, W a j * star (W a k)) *
          ((z j * x i j) * star (z k * x i k)) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by
      simp only [hW, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum, star_mul']
      refine sum_congr rfl fun j _ => ?_
      calc
        _ = (Fintype.card J : R) * ((z j * star (z j)) * (x i j * star (x i j))) := by ring
        _ = _ := by rw [hz, one_mul]

theorem concat_norm (W : J → J → R) (z : J → R) (x : I → J → R) (c : J → R)
    (hW : ∀ j k, ∑ a, W a j * star (W a k) = if j = k then (Fintype.card J : R) else 0)
    (hz : ∀ j, z j * star (z j) = 1)
    (hx : ∀ j, ∑ i, x i j * star (x i j) = c j) :
    ∑ i, ∑ a, concat W z x i a * star (concat W z x i a) =
      (Fintype.card J : R) * ∑ j, c j := by
  simp only [concat_row_norm W z x hW hz, ← mul_sum]
  rw [sum_comm]
  simp only [hx]

theorem concat_norm_length (W : J → J → R) (z : J → R) (x : I → J → R) (length : J → ℕ)
    (hW : ∀ j k, ∑ a, W a j * star (W a k) = if j = k then (Fintype.card J : R) else 0)
    (hz : ∀ j, z j * star (z j) = 1)
    (hx : ∀ j, ∑ i, x i j * star (x i j) = (Fintype.card I : R) * (length j : R)) :
    ∑ i, ∑ a, concat W z x i a * star (concat W z x i a) =
      ((Fintype.card J * Fintype.card I * ∑ j, length j : ℕ) : R) := by
  rw [concat_norm W z x _ hW hz hx, ← mul_sum]
  push_cast
  ring

end Young.Scalar
