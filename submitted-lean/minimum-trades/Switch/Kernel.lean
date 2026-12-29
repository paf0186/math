module

public import Switch.Span

@[expose] public section
open Matrix Finset
namespace Switch.Binary
variable {n : ℕ} {H Y Z : Mat n} {a i j k p q : Fin n}

variable {M : Bin n}

theorem constant_sum (h : H.IsHadamard) (hn : n % 8 = 4) (a p q : Fin n) :
    ∑ j, D (enc H) j a p = ∑ j, D (enc H) j a q := by
  have sum := D_even h.transpose hn p q
  have nc : (n : F) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
  have eq : ∀ x y : F, x+y = 0 → x = y := by decide
  simp only [D,enc,Pi.add_apply,transpose_apply,sum_add_distrib] at sum
  simp only [D,enc,Pi.add_apply,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nc,zero_mul,add_zero]
  exact eq _ _ sum

theorem diag_zero (h : H.IsHadamard) (hn : n % 8 = 4) (m : Good H a M)
    (off : ∀ j, i ≠ j → form H a M i j = 0) : form H a M i i = 0 := by
  have eq : ∑ j, form H a M i j = 0 := by
    unfold form dotProduct
    rw [sum_comm]
    simp_rw [← mul_sum,fun p => constant_sum h hn a p a]
    rw [← sum_mul,m.1,zero_mul]
  rwa [sum_eq_single i (fun j _ ji => off j (Ne.symm ji)) (by simp)] at eq

theorem const_of_zero (h : H.IsHadamard) (hn : n % 8 = 4) {v : Vec n}
    (ev : ∑ k, v k = 0) (zero : ∀ j, v ⬝ᵥ D (enc H) j a = 0) (p q) :
    v p = v q := by
  by_cases pq : p = q
  · rw [pq]
  let z := D (enc Hᵀ) q p
  have ez : ∑ j, z j = 0 := D_even h.transpose hn _ _
  have dot (j) : v ⬝ᵥ D (enc H) j a = v ⬝ᵥ enc H j + v ⬝ᵥ enc H a :=
    dotProduct_add _ _ _
  have fix (j) : v ⬝ᵥ enc H j = v ⬝ᵥ enc H a :=
    (show ∀ x y : F, x+y = 0 → x = y by decide) _ _ ((dot j).symm.trans (zero j))
  have l : ∑ j, z j * (v ⬝ᵥ enc H j) = 0 := by
    simp_rw [fix]
    rw [← sum_mul,ez,zero_mul]
  have changeSum : ∑ k, v k * (z ⬝ᵥ enc Hᵀ k) = 0 := by
    rw [← l]
    simp only [dotProduct,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    simp only [enc,transpose_apply]
    ring
  have gramSum : ∑ k, v k * (z ⬝ᵥ D (enc Hᵀ) k p) = 0 := by
    simp only [D,dotProduct_add,mul_add,sum_add_distrib,changeSum,← sum_mul,ev,zero_mul,add_zero]
  have entry (k) : z ⬝ᵥ D (enc Hᵀ) k p =
      1 + (if k = p then 1 else 0) + (if k = q then 1 else 0) := by
    by_cases kp : k = p
    · simp [kp,pq]
    by_cases kq : k = q
    · rw [kq]
      change z ⬝ᵥ z = _
      rw [square_sum,ez]
      simp [Ne.symm pq]
    · rw [gram h.transpose hn (Ne.symm pq) kp (Ne.symm kq)]
      simp [kp,kq]
  simp_rw [entry,mul_add] at gramSum
  simp [sum_add_distrib,ev,mul_ite] at gramSum
  exact (show ∀ x y : F, x+y = 0 → x = y by decide) _ _ gramSum

theorem kernel (h : H.IsHadamard) (hn : n % 8 = 4) (m : Good H a M)
    (top : ∀ k, M a k = 0) (left : ∀ i, i ≠ a → M i a + M a a = 0)
    (off : ∀ i j, i ≠ a → j ≠ a → i < j → form H a M i j = 0) : M = 0 := by
  have all (i j) : form H a M i j = 0 := by
    have aux (i j) (ij : i < j) : form H a M i j = 0 := by
      by_cases ia : i = a
      · simp [form,ia]
      by_cases ja : j = a
      · simp [form,ja]
      exact off i j ia ja ij
    have ne (i j) (ij : i ≠ j) : form H a M i j = 0 := by
      rcases lt_or_gt_of_ne ij with b|b
      · exact aux i j b
      · rw [m.2]; exact aux j i b
    by_cases ij : i = j
    · subst j; exact diag_zero h hn m (ne i)
    exact ne i j ij
  ext i k
  by_cases ia : i = a
  · simp [ia,top]
  have e := const_of_zero h hn (m.1 i) (a := a) (all i) k a
  rw [show D M i a a = 0 from left i ia] at e
  simpa [D,top] using e

end Switch.Binary
