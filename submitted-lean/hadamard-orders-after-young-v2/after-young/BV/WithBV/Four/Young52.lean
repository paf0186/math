/- Source: claude-review-four, Young/Review/Young52.lean. -/
import WithBV.Four.SecondReduce

/-!
# Young's Lemma 5.2, stated as a hypothesis, and the function `G`

`YoungLemma52` is Lemma 5.2 of Young, Hexagon 2612.08633v1, for linear
polynomials `a_i x + b_i` with `a_i ∈ {1, 2}` (the only ones used here;
this restriction makes the statement weaker than the published one).
The constants depend only on `C, c0, J`, as in the paper.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- `G` on integers, through the absolute value. -/
noncomputable def Gz (k : ℤ) : ℝ := Gf k.natAbs

/-- `K = a_1` for one polynomial, `a_1 a_2 (a_1 b_2 - a_2 b_1)` for two. -/
def Kof (j : ℕ) (a b : Fin 2 → ℤ) : ℤ :=
  if j = 1 then a 0 else a 0 * a 1 * (a 0 * b 1 - a 1 * b 0)

/-- Young, Lemma 5.2 (with `a_i ∈ {1,2}`): for `x` in one class modulo
`m <= Y^(1/5)`, `|x| <= CY`, with all `j` values `a_i x + b_i` prime and at
least `c0 Y`, and any `|z| <= CY`,
`sum_{x != z} G(x-z)^J << Y/(m (log Y)^j) G(K) G(m)^κ`. -/
def YoungLemma52 : Prop :=
  ∀ (C c0 : ℝ), 0 < C → 0 < c0 → ∀ J : ℕ, ∃ (A : ℝ) (κ : ℕ), 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ (j : ℕ) (a b : Fin 2 → ℤ), (j = 1 ∨ j = 2) → (∀ i, a i = 1 ∨ a i = 2) →
      (j = 2 → a 0 * b 1 - a 1 * b 0 ≠ 0) →
      ∀ (m : ℕ) (r z : ℤ), 1 ≤ m → (m:ℝ) ≤ Y ^ (1/5:ℝ) → |(z:ℝ)| ≤ C * Y →
        ∑ x ∈ (Icc (-⌊C*Y⌋) ⌊C*Y⌋).filter (fun x : ℤ => x ≡ r [ZMOD m] ∧ x ≠ z ∧
            ∀ i : Fin 2, (i : ℕ) < j → (a i * x + b i).natAbs.Prime ∧ c0 * Y ≤ a i * x + b i),
          Gz (x - z) ^ J ≤ A * Y / (m * log Y ^ j) * Gz (Kof j a b) * Gz m ^ κ

theorem one_le_prod_of {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have := prod_le_prod₀ (s := s) (f := fun _ => (1:ℝ)) (g := f) (fun _ _ => zero_le_one) h
  simpa using this

theorem Gf_one_le (k : ℕ) : 1 ≤ Gf k := by
  unfold Gf
  exact one_le_prod_of fun p hp => by
    have : (0:ℝ) ≤ 4/(p:ℝ) := by positivity
    linarith

theorem Gf_nonneg (k : ℕ) : 0 ≤ Gf k := le_trans zero_le_one (Gf_one_le k)

theorem Gf_mul_le (a b : ℕ) : Gf (a * b) ≤ Gf a * Gf b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h0 : Gf 0 = 1 := by simp [Gf]
    rw [zero_mul, h0, one_mul]; exact Gf_one_le b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h0 : Gf 0 = 1 := by simp [Gf]
    rw [mul_zero, h0, mul_one]; exact Gf_one_le a
  unfold Gf
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  have one : ∀ p ∈ a.primeFactors ∪ b.primeFactors, (1:ℝ) ≤ 1 + 4/(p:ℝ) := fun p _ => by
    have : (0:ℝ) ≤ 4/(p:ℝ) := by positivity
    linarith
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 + 4/(p:ℝ))
      ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 + 4/(p:ℝ))) *
          ∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 + 4/(p:ℝ)) :=
        le_mul_of_one_le_right (prod_nonneg fun p hp => by linarith [one p hp])
          (one_le_prod_of fun p hp => by
            have : (0:ℝ) ≤ 4/(p:ℝ) := by positivity
            linarith)
    _ = _ := prod_union_inter

theorem Gz_mul_le (a b : ℤ) : Gz (a * b) ≤ Gz a * Gz b := by
  unfold Gz; rw [Int.natAbs_mul]; exact Gf_mul_le _ _

theorem Gz_one_le (k : ℤ) : 1 ≤ Gz k := Gf_one_le _

theorem Gz_neg (k : ℤ) : Gz (-k) = Gz k := by unfold Gz; rw [Int.natAbs_neg]

/-- `G(p) = 1 + 4/p <= 2` for a prime `p >= 5`, and `G(p) <= 3` for every prime. -/
theorem Gz_prime_le {p : ℕ} (hp : p.Prime) : Gz p ≤ 3 := by
  unfold Gz Gf
  rw [Int.natAbs_natCast, hp.primeFactors, prod_singleton]
  have : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : 4/(p:ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- First integral of (eq:four-holder): `int g^(3/2) 1_{g | v-v'} dmu << 1`. -/
def HolderI1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X), ∑ v' ∈ Vs (Yof X),
      (if ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
        w2 L v * w2 L' v' * (Nat.gcd L L' * √(Nat.gcd L L')) else 0) ≤ C * Yof X ^ 4

/-- Second integral of (eq:four-holder): `int G(D)^6 dmu << 1` over `D != 0`. -/
def HolderI2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X), ∑ v' ∈ Vs (Yof X),
      (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gf (Dz L v L' v').natAbs ^ 6 else 0) ≤
        C * Yof X ^ 4

/-- Young's inequality with exponents `3/2` and `3`. -/
theorem young32 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ 2/3 * (a * √a) + 1/3 * b^3 := by
  set s := √a
  have s0 : 0 ≤ s := sqrt_nonneg a
  have hs : s * s = a := mul_self_sqrt ha
  rw [← hs]
  nlinarith [mul_nonneg (sq_nonneg (s - b)) (by positivity : 0 ≤ 2*s + b)]

theorem holderSum_of (h1 : HolderI1) (h2 : HolderI2) : HolderSum := by
  obtain ⟨C1, hC1, e1⟩ := h1
  obtain ⟨C2, hC2, e2⟩ := h2
  refine ⟨2/3 * C1 + 1/3 * C2, by positivity, ?_⟩
  filter_upwards [e1, e2] with X e1 e2
  have pt : ∀ L v L' v' : ℕ, (if v ≠ v' ∧ (L:ℤ) - v ≠ (L':ℤ) - v' ∧ ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v')
      then w2 L v * w2 L' v' * Nat.gcd L L' * Gf (Dz L v L' v').natAbs ^ 2 else 0) ≤
      2/3 * (if ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
        w2 L v * w2 L' v' * (Nat.gcd L L' * √(Nat.gcd L L')) else 0) +
      1/3 * (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gf (Dz L v L' v').natAbs ^ 6 else 0) := by
    intro L v L' v'
    have w0 := mul_nonneg (w2_nonneg L v) (w2_nonneg L' v')
    by_cases h : v ≠ v' ∧ (L:ℤ) - v ≠ (L':ℤ) - v' ∧ ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v')
    · have nd : ¬ disc L v L' v' := by rintro (h' | h'); exact h.1 h'; exact h.2.1 h'
      rw [if_pos h, if_pos h.2.2, if_pos nd]
      have y := young32 (a := (Nat.gcd L L' : ℝ)) (b := Gf (Dz L v L' v').natAbs ^ 2)
        (by positivity) (by positivity)
      have e : (Gf (Dz L v L' v').natAbs ^ 2)^3 = Gf (Dz L v L' v').natAbs ^ 6 := by ring
      rw [e] at y
      calc w2 L v * w2 L' v' * Nat.gcd L L' * Gf (Dz L v L' v').natAbs ^ 2
          = w2 L v * w2 L' v' * ((Nat.gcd L L' : ℝ) * Gf (Dz L v L' v').natAbs ^ 2) := by ring
        _ ≤ w2 L v * w2 L' v' * (2/3 * ((Nat.gcd L L' : ℝ) * √(Nat.gcd L L')) +
              1/3 * Gf (Dz L v L' v').natAbs ^ 6) := mul_le_mul_of_nonneg_left y w0
        _ = _ := by ring
    · rw [if_neg h]
      have a : 0 ≤ (if ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
          w2 L v * w2 L' v' * (Nat.gcd L L' * √(Nat.gcd L L')) else 0) := by
        split <;> [positivity; exact le_rfl]
      have b : 0 ≤ (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gf (Dz L v L' v').natAbs ^ 6
          else 0) := by
        split <;> [exact mul_nonneg w0 (pow_nonneg (Gf_nonneg _) _); exact le_rfl]
      linarith
  calc _ ≤ ∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X), ∑ v' ∈ Vs (Yof X),
        (2/3 * (if ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
          w2 L v * w2 L' v' * (Nat.gcd L L' * √(Nat.gcd L L')) else 0) +
        1/3 * (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gf (Dz L v L' v').natAbs ^ 6
          else 0)) :=
        sum_le_sum fun L _ => sum_le_sum fun v _ => sum_le_sum fun L' _ =>
          sum_le_sum fun v' _ => pt L v L' v'
    _ = 2/3 * (∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X), ∑ v' ∈ Vs (Yof X),
          (if ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
            w2 L v * w2 L' v' * (Nat.gcd L L' * √(Nat.gcd L L')) else 0)) +
        1/3 * (∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X), ∑ v' ∈ Vs (Yof X),
          (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gf (Dz L v L' v').natAbs ^ 6 else 0)) := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ 2/3 * (C1 * Yof X ^ 4) + 1/3 * (C2 * Yof X ^ 4) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left e1 (by norm_num)
        · exact mul_le_mul_of_nonneg_left e2 (by norm_num)
    _ = (2/3 * C1 + 1/3 * C2) * Yof X ^ 4 := by ring

end Young.Review
