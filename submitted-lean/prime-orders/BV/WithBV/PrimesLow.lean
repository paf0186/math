/- Source: claude-review-primes, Young/PrimesLow.lean. -/
import WithBV.PrimesInputs

/-!
# Few auxiliary divisors is rare among primes

The first and second moments of `W(p) = #{r ∈ P : r ∣ p - 1}` over primes
`p ≤ x`, from a Bombieri-Vinogradov bound at the moduli `r` and `r r'`,
followed by Chebyshev's inequality (primes.tex, "The shifted count").
-/

open Finset
namespace Young.PrimesReview
open scoped Classical

noncomputable def primesTo (x : ℕ) : Finset ℕ := (Icc 1 x).filter Nat.Prime

/-- Number of auxiliary primes dividing `p - 1`. -/
noncomputable def W (P : Finset ℕ) (p : ℕ) : ℝ := ((P.filter (· ∣ p - 1)).card : ℝ)

theorem modEq_one_iff {p q : ℕ} (hp : 1 ≤ p) : p ≡ 1 [MOD q] ↔ q ∣ p - 1 :=
  ⟨fun h => (Nat.modEq_iff_dvd' hp).mp h.symm, fun h => ((Nat.modEq_iff_dvd' hp).mpr h).symm⟩

theorem piAP_one {x q : ℕ} :
    piAP x q 1 = ((primesTo x).filter (q ∣ · - 1)).card := by
  unfold piAP primesTo
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro p hp
  have := (mem_Icc.mp hp).1
  rw [modEq_one_iff this]

theorem piAP_one_one {x : ℕ} : piAP x 1 1 = (primesTo x).card := by
  rw [piAP_one]; simp

/-- Sums over pairs of distinct primes of a nonnegative function of the
product are at most twice the sum over all moduli. -/
theorem offDiag_le {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime) {Q : ℕ}
    (hQ : ∀ r ∈ P, ∀ s ∈ P, r*s ≤ Q) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ z ∈ P.offDiag, f (z.1*z.2) ≤ 2 * ∑ q ∈ Icc 1 Q, f q := by
  rw [Finset.sum_comp]
  have fib : ∀ y ∈ P.offDiag.image (fun z : ℕ × ℕ => z.1*z.2),
      ((P.offDiag.filter fun z : ℕ × ℕ => z.1*z.2 = y).card) ≤ 2 := by
    intro y hy
    obtain ⟨⟨r,s⟩,hz,rfl⟩ := mem_image.mp hy
    have sub : P.offDiag.filter (fun z : ℕ × ℕ => z.1*z.2 = r*s) ⊆ {(r,s),(s,r)} := by
      intro ⟨a,b⟩ hab
      obtain ⟨hab,e⟩ := mem_filter.mp hab
      obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
      obtain ⟨hr,hs,_⟩ := mem_offDiag.mp hz
      have pa := hP a ha
      have pb := hP b hb
      have pr := hP r hr
      have ps := hP s hs
      simp only at e
      have ad : a ∣ r*s := e ▸ dvd_mul_right a b
      rcases (Nat.Prime.dvd_mul pa).mp ad with h | h
      · have ar := (Nat.prime_dvd_prime_iff_eq pa pr).mp h
        subst ar
        have : b = s := Nat.eq_of_mul_eq_mul_left pa.pos e
        simp [this]
      · have as := (Nat.prime_dvd_prime_iff_eq pa ps).mp h
        subst as
        have : b = r := Nat.eq_of_mul_eq_mul_left pa.pos (by rw [e]; ring)
        simp [this]
    exact (card_le_card sub).trans (card_insert_le _ _)
  calc ∑ y ∈ P.offDiag.image (fun z : ℕ × ℕ => z.1*z.2),
        (P.offDiag.filter fun z : ℕ × ℕ => z.1*z.2 = y).card • f y
      ≤ ∑ y ∈ P.offDiag.image (fun z : ℕ × ℕ => z.1*z.2), 2 * f y := by
        apply sum_le_sum
        intro y hy
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fib y hy) (hf y)
    _ = 2 * ∑ y ∈ P.offDiag.image (fun z : ℕ × ℕ => z.1*z.2), f y := by rw [mul_sum]
    _ ≤ 2 * ∑ q ∈ Icc 1 Q, f q := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hf q)
        intro y hy
        obtain ⟨⟨r,s⟩,hz,rfl⟩ := mem_image.mp hy
        obtain ⟨hr,hs,_⟩ := mem_offDiag.mp hz
        exact mem_Icc.mpr ⟨Nat.mul_pos (hP r hr).pos (hP s hs).pos, hQ r hr s hs⟩

/-- Reciprocal sum `∑ 1/(r-1) = ∑ 1/φ(r)`. -/
noncomputable def recipPhi (P : Finset ℕ) : ℝ := ∑ r ∈ P, 1/((r:ℝ)-1)

/-- The variance estimate and Chebyshev: if `E` bounds the Bombieri-Vinogradov
sum at class one for moduli up to `Q`, and all `r, r r'` are at most `Q`,
then the number of primes `p ≤ x` with `W(p) < S/2`, `S = ∑ 1/(r-1) ≥ 1`, is
at most `4 L/S + 24 E`, for any main term `L ≥ 0` (`Li(x)` or `π(x)`). -/
theorem low_count {x Q : ℕ} {P : Finset ℕ} {E L : ℝ}
    (hP : ∀ r ∈ P, r.Prime) (hQ : ∀ r ∈ P, ∀ s ∈ P, r*s ≤ Q) (hQ1 : 1 ≤ Q)
    (hPQ : ∀ r ∈ P, r ≤ Q) (hLi : 0 ≤ L)
    (bv : ∑ q ∈ Icc 1 Q, |(piAP x q 1 : ℝ) - L / (Nat.totient q : ℝ)| ≤ E)
    (hS : 1 ≤ recipPhi P) :
    (((primesTo x).filter fun p => W P p < recipPhi P / 2).card : ℝ)
      ≤ 4 * L / recipPhi P + 24 * E := by
  set S := recipPhi P
  set f : ℕ → ℝ := fun q => |(piAP x q 1 : ℝ) - L / (Nat.totient q : ℝ)|
  have f0 : ∀ q, 0 ≤ f q := fun q => abs_nonneg _
  have E0 : 0 ≤ E := (sum_nonneg fun q _ => f0 q).trans bv
  set T := primesTo x
  set A1 := ∑ p ∈ T, W P p
  set A2 := ∑ p ∈ T, W P p ^ 2
  have r1 : ∀ r ∈ P, (1:ℝ) < r := fun r hr => by exact_mod_cast (hP r hr).one_lt
  have tot1 : ∀ r ∈ P, (Nat.totient r : ℝ) = (r:ℝ) - 1 := fun r hr => by
    rw [Nat.totient_prime (hP r hr), Nat.cast_sub (hP r hr).one_le]; simp
  -- first moment
  have hA1 : A1 = ∑ r ∈ P, (piAP x r 1 : ℝ) := by
    simp only [A1, W, piAP_one]
    simp_rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    rw [sum_comm]
  have e1 : |A1 - L * S| ≤ E := by
    have : A1 - L * S = ∑ r ∈ P, ((piAP x r 1 : ℝ) - L / (Nat.totient r : ℝ)) := by
      rw [hA1, sum_sub_distrib]
      congr 1
      simp only [S, recipPhi, mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [tot1 r hr]; ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ bv)
    apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => f0 q)
    intro r hr
    exact mem_Icc.mpr ⟨(hP r hr).pos, hPQ r hr⟩
  -- second moment
  have hA2 : A2 = A1 + ∑ z ∈ P.offDiag, (piAP x (z.1*z.2) 1 : ℝ) := by
    have sq : ∀ p, W P p ^ 2 = ∑ z ∈ P ×ˢ P,
        (if z.1 ∣ p - 1 ∧ z.2 ∣ p - 1 then (1:ℝ) else 0) := by
      intro p
      simp only [W, card_eq_sum_ones, Nat.cast_sum, sum_filter, sq, sum_mul_sum, sum_product]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
      split_ifs <;> simp_all
    have split : ∀ p, ∑ z ∈ P ×ˢ P, (if z.1 ∣ p - 1 ∧ z.2 ∣ p - 1 then (1:ℝ) else 0) =
        W P p + ∑ z ∈ P.offDiag, (if z.1*z.2 ∣ p - 1 then (1:ℝ) else 0) := by
      intro p
      rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
      congr 1
      · rw [diag, sum_map]
        simp only [Function.diag, Function.Embedding.coeFn_mk, and_self, W, card_filter,
          Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      · apply sum_congr rfl
        intro z hz
        obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp hz
        have cop : Nat.Coprime z.1 z.2 :=
          (Nat.coprime_primes (hP _ h1) (hP _ h2)).mpr ne
        congr 1
        exact propext ⟨fun ⟨a,b⟩ => cop.mul_dvd_of_dvd_of_dvd a b,
          fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩⟩
    simp only [A2, sq, split, sum_add_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [piAP_one, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    simp [T]
  have e2 : |∑ z ∈ P.offDiag, (piAP x (z.1*z.2) 1 : ℝ) -
      L * ∑ z ∈ P.offDiag, 1/(((z.1:ℝ)-1)*((z.2:ℝ)-1))| ≤ 2*E := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := offDiag_le hP hQ f f0
    refine le_trans (le_of_eq ?_) (this.trans (by linarith))
    apply sum_congr rfl
    intro z hz
    obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp hz
    have cop : Nat.Coprime z.1 z.2 := (Nat.coprime_primes (hP _ h1) (hP _ h2)).mpr ne
    simp only [f]
    rw [Nat.totient_mul cop, Nat.cast_mul, tot1 _ h1, tot1 _ h2]
    ring_nf
  have S2le : ∑ z ∈ P.offDiag, 1/(((z.1:ℝ)-1)*((z.2:ℝ)-1)) ≤ S^2 := by
    have : S^2 = ∑ z ∈ P ×ˢ P, 1/(((z.1:ℝ)-1)*((z.2:ℝ)-1)) := by
      simp only [S, recipPhi, sq, sum_mul_sum, sum_product]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
      rw [one_div_mul_one_div]
    rw [this]
    apply sum_le_sum_of_subset_of_nonneg (fun z hz => mem_product.mpr ⟨(mem_offDiag.mp hz).1, (mem_offDiag.mp hz).2.1⟩)
    intro z hz _
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    have := r1 _ h1; have := r1 _ h2
    apply div_nonneg zero_le_one; nlinarith
  have e0 : |(T.card : ℝ) - L| ≤ E := by
    have h1 : f 1 ≤ E := (single_le_sum (fun q _ => f0 q)
      (mem_Icc.mpr ⟨le_refl 1, hQ1⟩)).trans bv
    simpa [f, piAP_one_one, T] using h1
  -- variance
  have var : ∑ p ∈ T, (W P p - S)^2 ≤ L * S + E*(3 + 2*S + S^2) := by
    have expand : ∑ p ∈ T, (W P p - S)^2 = A2 - 2*S*A1 + S^2*T.card := by
      have pt : ∀ p, (W P p - S)^2 = W P p^2 - 2*S*W P p + S^2 := fun p => by ring
      simp_rw [pt]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    rw [expand, hA2]
    have a := abs_le.mp e1
    have b := abs_le.mp e2
    have c := abs_le.mp e0
    have S1 : 0 ≤ S := by linarith
    have liS2 := mul_le_mul_of_nonneg_left S2le hLi
    nlinarith [mul_le_mul_of_nonneg_left c.2 (sq_nonneg S), mul_le_mul_of_nonneg_left a.1
      (by linarith : (0:ℝ) ≤ 2*S)]
  -- Chebyshev
  set D := T.filter fun p => W P p < S/2
  have cheb : (D.card : ℝ) * (S/2)^2 ≤ ∑ p ∈ T, (W P p - S)^2 := by
    calc (D.card : ℝ) * (S/2)^2 = ∑ _ ∈ D, (S/2)^2 := by simp
      _ ≤ ∑ p ∈ D, (W P p - S)^2 := by
        apply sum_le_sum
        intro p hp
        have lt := (mem_filter.mp hp).2
        have W0 : 0 ≤ W P p := by unfold W; positivity
        nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
  have S0 : 0 < S := by linarith
  have key : (D.card : ℝ) * S^2 ≤ 4*(L * S + E*(3 + 2*S + S^2)) := by nlinarith
  rw [div_add' _ _ _ S0.ne', le_div_iff₀ S0]
  have : 4*(L*S + E*(3+2*S+S^2)) ≤ (4*L + 24*E*S)*S := by
    nlinarith [mul_nonneg E0 (mul_nonneg (by linarith : (0:ℝ) ≤ S - 1)
      (by linarith : (0:ℝ) ≤ 5*S + 3))]
  nlinarith

end Young.PrimesReview
