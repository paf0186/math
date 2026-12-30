/- Source: claude-review-primes, Young/PrimesBad.lean.
   Generalized to count either valid triples or matrix widths. -/
import WithBV.PrimesLow

/-!
# Bad pairs: auxiliary prime divisors with an exceptional cofactor

primes.tex, "Exceptional cofactors on shifted primes". A bad pair `(p, r)`
writes `p = 2^(i+1) r n + 1` with `n` odd and exceptional. We bound the
pairs by Cauchy-Schwarz from a second moment of
`B(n) = #{r : 2^(i+1) r n + 1 prime}` (Young's Lemmas 5.1 and 5.2) and the
exceptional count of almost.tex.
-/

open Finset
namespace Young.PrimesReview
open scoped Classical
open Young.Results

/-! ## Young's weight G -/

theorem one_le_G (k : ℤ) : 1 ≤ G k :=
  Finset.one_le_prod₀ fun p _ => by
    have : (0:ℝ) ≤ 4/(p:ℝ) := by positivity
    linarith

theorem G_zero : G 0 = 1 := by simp [G]

theorem G_mul (a b : ℤ) : G (a*b) ≤ G a * G b := by
  by_cases h : a = 0 ∨ b = 0
  · have : a*b = 0 := by rcases h with h|h <;> simp [h]
    rw [this, G_zero]
    nlinarith [one_le_G a, one_le_G b]
  · push Not at h
    unfold G
    rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr h.1)
      (Int.natAbs_ne_zero.mpr h.2)]
    have key := Finset.prod_union_inter (s₁ := a.natAbs.primeFactors)
      (s₂ := b.natAbs.primeFactors) (f := fun p : ℕ => 1 + 4/(p:ℝ))
    have i1 : 1 ≤ ∏ p ∈ a.natAbs.primeFactors ∩ b.natAbs.primeFactors, (1 + 4/(p:ℝ)) :=
      Finset.one_le_prod₀ fun p _ => by
        have : (0:ℝ) ≤ 4/(p:ℝ) := by positivity
        linarith
    have u0 : 0 ≤ ∏ p ∈ a.natAbs.primeFactors ∪ b.natAbs.primeFactors, (1 + 4/(p:ℝ)) :=
      Finset.prod_nonneg fun p _ => by positivity
    nlinarith

theorem G_neg (a : ℤ) : G (-a) = G a := by simp [G, Int.natAbs_neg]

theorem G_two_pow (a : ℕ) : G ((2:ℤ)^a) ≤ 3 := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp [G]
  · unfold G
    rw [Int.natAbs_pow, show (2:ℤ).natAbs = 2 by rfl,
      Nat.primeFactors_prime_pow h.ne' Nat.prime_two]
    norm_num

theorem G_prime {r : ℕ} (hr : r.Prime) : G (r:ℤ) = 1 + 4/(r:ℝ) := by
  unfold G
  rw [Int.natAbs_natCast, hr.primeFactors]
  simp

theorem G_prime_le {r : ℕ} (hr : r.Prime) (h4 : 4 ≤ r) : G (r:ℤ) ≤ 2 := by
  rw [G_prime hr]
  have : (4:ℝ) ≤ r := by exact_mod_cast h4
  have : 4/(r:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr this
  linarith

/-! ## Reduction of bad pairs to exceptional cofactors -/

/-- Success at a given cofactor, auxiliary divisor and dyadic exponent. -/
abbrev Criterion := ℕ → ℕ → ℕ → Prop

def Increases (ok : Criterion) : Prop :=
  ∀ {n r s k : ℕ}, r ≤ s → ok n r k → ok n s k

def usableFor (ok : Criterion) (p r k : ℕ) : Prop :=
  ∃ j n : ℕ, Odd n ∧ p-1 = 2^(j+1)*(r*n) ∧ ok n r k

noncomputable def badFor (ok : Criterion) (P : Finset ℕ) (k p : ℕ) :=
  (divisors P p).filter fun r => ¬usableFor ok p r k

def BadCountFor (ok : Criterion) (x k : ℕ) (P : Finset ℕ) (S ε : ℝ) : Prop :=
  ∑ p ∈ Results.primes x, ((badFor ok P k p).card:ℝ) ≤ S*(ε/2*(x/Real.log x))

noncomputable def badSetFor (ok : Criterion) (x k J : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => Odd n ∧ ¬ok n (2^J) k

noncomputable def hitSetFor (ok : Criterion) (x k J A r : ℕ) : Finset ℕ :=
  (badSetFor ok x k J).filter fun n => A*r*n+1 ∈ primesTo x

theorem bad_reduce {ok : Criterion} (mono : Increases ok) {x k J : ℕ} {P : Finset ℕ} (hJ : ∀ r ∈ P, 2^J ≤ r) :
    (∑ p ∈ Results.primes x, ((badFor ok P k p).card : ℝ)) ≤
      ∑ i ∈ range x, ∑ r ∈ P, ((hitSetFor ok x k J (2^(i+1)) r).card : ℝ) := by
  have step1 : ∑ p ∈ Results.primes x, (badFor ok P k p).card =
      ∑ r ∈ P, ((Results.primes x).filter fun p => Shift p r ∧ ¬usableFor ok p r k).card := by
    simp only [badFor, Results.divisors, filter_filter, card_filter]
    exact sum_comm
  have step2 : ∀ r ∈ P, ((Results.primes x).filter fun p => Shift p r ∧ ¬usableFor ok p r k).card
      ≤ ∑ i ∈ range x, (hitSetFor ok x k J (2^(i+1)) r).card := by
    intro r hr
    have r1 : 1 ≤ r := le_trans Nat.one_le_two_pow (hJ r hr)
    suffices sub : ((Results.primes x).filter fun p => Shift p r ∧ ¬usableFor ok p r k) ⊆
        (range x).biUnion fun i => (hitSetFor ok x k J (2^(i+1)) r).image fun n => 2^(i+1)*r*n+1 from
      (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le))
    intro p hp
    obtain ⟨hp, ⟨j,n,on,eq⟩, nu⟩ := mem_filter.mp hp
    obtain ⟨hpx, pr⟩ := mem_filter.mp hp
    have px := (mem_Icc.mp hpx).2
    have p2 := pr.two_le
    have n1 := on.pos
    have rn : 1 ≤ r*n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have big : 2^(j+1) ≤ p - 1 := by rw [eq]; exact Nat.le_mul_of_pos_right _ rn
    have nle : n ≤ p - 1 := by
      rw [eq]
      calc n ≤ r*n := Nat.le_mul_of_pos_left n (by omega)
        _ ≤ 2^(j+1)*(r*n) := Nat.le_mul_of_pos_left _ (by positivity)
    have jx : j < x := by
      have := Nat.lt_two_pow_self (n := j+1)
      omega
    have peq : 2^(j+1)*r*n+1 = p := by rw [mul_assoc, ← eq]; omega
    refine mem_biUnion.mpr ⟨j, mem_range.mpr jx, mem_image.mpr ⟨n, ?_, peq⟩⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨n1, by omega⟩, on, ?_⟩, ?_⟩
    · exact fun good => nu ⟨j, n, on, eq, mono (hJ r hr) good⟩
    · rw [peq]; exact hp
  have := (step1.le.trans (sum_le_sum step2))
  rw [sum_comm] at this
  exact_mod_cast this

/-! ## Second moment of the hit counts -/

/-- `B(n) = #{r ∈ Pj : A r n + 1 prime}`. -/
noncomputable def hits (Pj : Finset ℕ) (A n : ℕ) : ℝ :=
  ((Pj.filter fun r => (A*r*n+1).Prime).card : ℝ)

theorem G_K_le {A r s : ℕ} (a : ℕ) (hA : A = 2^a) (hr : r.Prime) (hs : s.Prime)
    (r4 : 4 ≤ r) (s4 : 4 ≤ s) :
    G ((A*r:ℕ)*(A*s:ℕ)*(((A*r:ℕ):ℤ)*(1:ℕ) - (A*s:ℕ)*(1:ℕ))) ≤ 108 * G ((s:ℤ) - r) := by
  subst hA
  have e : (((2^a*r:ℕ):ℤ))*(2^a*s:ℕ)*(((2^a*r:ℕ):ℤ)*(1:ℕ) - (2^a*s:ℕ)*(1:ℕ)) =
      ((2:ℤ)^a*r)*((2:ℤ)^a*s)*((2:ℤ)^a*(-((s:ℤ) - r))) := by push_cast; ring
  rw [e]
  have g2 := G_two_pow a
  have gr := G_prime_le hr r4
  have gs := G_prime_le hs s4
  have h1 := one_le_G ((2:ℤ)^a)
  have h2 := one_le_G (r:ℤ)
  have h3 := one_le_G (s:ℤ)
  have h4 := one_le_G ((s:ℤ) - r)
  have m1 := G_mul ((2:ℤ)^a) r
  have m2 := G_mul ((2:ℤ)^a) s
  have m3 := G_mul ((2:ℤ)^a) (-((s:ℤ) - r))
  have m4 := G_mul (((2:ℤ)^a*r)*((2:ℤ)^a*s)) ((2:ℤ)^a*(-((s:ℤ) - r)))
  have m5 := G_mul ((2:ℤ)^a*r) ((2:ℤ)^a*s)
  rw [G_neg] at m3
  have p1 : G ((2:ℤ)^a*r) ≤ 6 := by nlinarith
  have p2 : G ((2:ℤ)^a*s) ≤ 6 := by nlinarith
  have p3 : G ((2:ℤ)^a*(-((s:ℤ) - r))) ≤ 3 * G ((s:ℤ) - r) := by nlinarith
  have q1 := one_le_G ((2:ℤ)^a*r)
  have q2 := one_le_G ((2:ℤ)^a*s)
  have q3 := one_le_G ((2:ℤ)^a*(-((s:ℤ) - r)))
  have p4 : G (((2:ℤ)^a*r)*((2:ℤ)^a*s)) ≤ 36 := by nlinarith
  have q4 := one_le_G (((2:ℤ)^a*r)*((2:ℤ)^a*s))
  nlinarith

/-- Second moment of `B(n)` over `n ∈ [n₀, n₀+M)` from Young's Lemma 5.1: the
diagonal costs `|Pj| M`, each off-diagonal pair `C M/(log M)^2 G(K)`. -/
theorem second_moment {C : ℝ}
    (l51 : ∀ M s a₁ b₁ a₂ b₂ : ℕ, 2 ≤ M → 0 < a₁ → 0 < a₂ →
      (a₁:ℤ)*b₂ - a₂*b₁ ≠ 0 →
      (((Ico s (s+M)).filter fun n =>
          (a₁*n+b₁).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₁*n+b₁ ∧
          (a₂*n+b₂).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₂*n+b₂).card : ℝ)
        ≤ C * M / Real.log M ^ 2 * G ((a₁:ℤ)*a₂*((a₁:ℤ)*b₂ - a₂*b₁)))
    {Pj : Finset ℕ} {A a n₀ M : ℕ} (hA : A = 2^a) (hP : ∀ r ∈ Pj, r.Prime ∧ 4 ≤ r)
    (M2 : 2 ≤ M) (small : (M:ℝ)^(1/100:ℝ) < n₀) {β : ℝ}
    (card : (Pj.card : ℝ) ≤ β)
    (gsum : ∀ r ∈ Pj, ∑ s ∈ Pj.filter (· ≠ r), G ((s:ℤ) - r) ≤ β) :
    ∑ n ∈ Ico n₀ (n₀+M), hits Pj A n ^ 2 ≤
      β * M + 108 * |C| * M / Real.log M ^ 2 * β^2 := by
  have A0 : 0 < A := by rw [hA]; positivity
  set I := Ico n₀ (n₀+M)
  have sq : ∀ n, hits Pj A n ^ 2 = ∑ z ∈ Pj ×ˢ Pj,
      (if (A*z.1*n+1).Prime ∧ (A*z.2*n+1).Prime then (1:ℝ) else 0) := by
    intro n
    simp only [hits, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      sq, sum_mul_sum, sum_product]
    apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _
    split_ifs <;> simp_all
  simp_rw [sq]
  rw [sum_comm, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
  have Mpos : (0:ℝ) ≤ M / Real.log M ^ 2 := by positivity
  have diag_le : ∑ z ∈ Pj.diag, ∑ n ∈ I,
      (if (A*z.1*n+1).Prime ∧ (A*z.2*n+1).Prime then (1:ℝ) else 0) ≤ β * M := by
    rw [diag, sum_map]
    calc _ ≤ ∑ r ∈ Pj, (M:ℝ) := by
          apply sum_le_sum; intro r _
          calc _ ≤ ∑ n ∈ I, (1:ℝ) := sum_le_sum fun n _ => by split_ifs <;> norm_num
            _ = M := by simp [I]
      _ = Pj.card * M := by simp
      _ ≤ β * M := by gcongr
  have off_le : ∀ z ∈ Pj.offDiag, ∑ n ∈ I,
      (if (A*z.1*n+1).Prime ∧ (A*z.2*n+1).Prime then (1:ℝ) else 0) ≤
        108 * |C| * (M / Real.log M ^ 2) * G ((z.2:ℤ) - z.1) := by
    intro z hz
    obtain ⟨h1, h2, ne⟩ := mem_offDiag.mp hz
    obtain ⟨p1, r4⟩ := hP _ h1
    obtain ⟨p2, s4⟩ := hP _ h2
    have det : ((A*z.1:ℕ):ℤ)*(1:ℕ) - (A*z.2:ℕ)*(1:ℕ) ≠ 0 := by
      intro h
      apply ne
      have : ((A*z.1:ℕ):ℤ) = (A*z.2:ℕ) := by simpa using sub_eq_zero.mp h
      exact Nat.eq_of_mul_eq_mul_left A0 (by exact_mod_cast this)
    have bound := l51 M n₀ (A*z.1) 1 (A*z.2) 1 M2 (by positivity) (by positivity) det
    have cnt : ∑ n ∈ I, (if (A*z.1*n+1).Prime ∧ (A*z.2*n+1).Prime then (1:ℝ) else 0) =
        (((Ico n₀ (n₀+M)).filter fun n =>
          (A*z.1*n+1).Prime ∧ (M:ℝ)^(1/100:ℝ) < ((A*z.1:ℕ):ℝ)*n + ((1:ℕ):ℝ) ∧
          (A*z.2*n+1).Prime ∧ (M:ℝ)^(1/100:ℝ) < ((A*z.2:ℕ):ℝ)*n + ((1:ℕ):ℝ)).card : ℝ) := by
      rw [card_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro n hn
      have nn : n₀ ≤ n := (mem_Ico.mp hn).1
      have big : ∀ t : ℕ, 1 ≤ t → (M:ℝ)^(1/100:ℝ) < ((A*t:ℕ):ℝ)*n + ((1:ℕ):ℝ) := by
        intro t ht
        have : n₀ ≤ A*t*n+1 := by
          have : n ≤ A*t*n := Nat.le_mul_of_pos_left n (Nat.mul_pos A0 ht)
          omega
        have h' := small.trans_le (by exact_mod_cast this : (n₀:ℝ) ≤ ((A*t*n+1 : ℕ):ℝ))
        push_cast at h' ⊢
        linarith
      have b1 := big z.1 (by omega)
      have b2 := big z.2 (by omega)
      by_cases h : (A*z.1*n+1).Prime ∧ (A*z.2*n+1).Prime
      · simp only [h, b1, b2, and_self, if_true]; norm_num
      · rw [if_neg h, if_neg (by tauto)]; simp
    rw [cnt]
    refine bound.trans ?_
    have g := G_K_le a hA p1 p2 r4 s4
    have g0 : 0 ≤ G ((A*z.1:ℕ)*(A*z.2:ℕ)*(((A*z.1:ℕ):ℤ)*(1:ℕ) - (A*z.2:ℕ)*(1:ℕ))) :=
      le_trans zero_le_one (one_le_G _)
    have hC : C ≤ |C| := le_abs_self C
    have k1 : C * M / Real.log M ^ 2 * G ((A*z.1:ℕ)*(A*z.2:ℕ)*(((A*z.1:ℕ):ℤ)*(1:ℕ) - (A*z.2:ℕ)*(1:ℕ)))
        ≤ |C| * (M / Real.log M ^ 2) *
          G ((A*z.1:ℕ)*(A*z.2:ℕ)*(((A*z.1:ℕ):ℤ)*(1:ℕ) - (A*z.2:ℕ)*(1:ℕ))) := by
      rw [show C * M / Real.log M ^ 2 = C * (M / Real.log M ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC Mpos) g0
    have k2 := mul_le_mul_of_nonneg_left g (mul_nonneg (abs_nonneg C) Mpos)
    linarith
  have off_sum : ∑ z ∈ Pj.offDiag, ∑ n ∈ I,
      (if (A*z.1*n+1).Prime ∧ (A*z.2*n+1).Prime then (1:ℝ) else 0) ≤
        108 * |C| * (M / Real.log M ^ 2) * β^2 := by
    refine (sum_le_sum off_le).trans ?_
    rw [← mul_sum]
    gcongr
    have : ∑ z ∈ Pj.offDiag, G ((z.2:ℤ) - z.1) =
        ∑ r ∈ Pj, ∑ s ∈ Pj.filter (· ≠ r), G ((s:ℤ) - r) := by
      have od : Pj.offDiag = (Pj ×ˢ Pj).filter (fun z => z.1 ≠ z.2) := by
        ext z; simp [mem_offDiag, mem_product, and_assoc]
      rw [od, sum_filter, sum_product]
      apply sum_congr rfl; intro r _
      rw [sum_filter]
      apply sum_congr rfl; intro s _
      by_cases h : s = r
      · simp [h]
      · simp [h, Ne.symm h]
    rw [this]
    have b0 : 0 ≤ β := le_trans (by positivity) card
    calc _ ≤ ∑ r ∈ Pj, β := sum_le_sum gsum
      _ = Pj.card * β := by simp
      _ ≤ β * β := by gcongr
      _ = β^2 := by ring
  have := add_le_add diag_le off_sum
  refine this.trans (le_of_eq ?_)
  ring

/-- Cauchy-Schwarz on one block of cofactors. -/
theorem block_cs (I B : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ I.filter (· ∈ B), f n ≤ √((I.filter (· ∈ B)).card : ℝ) * √(∑ n ∈ I, f n ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt I (fun n => if n ∈ B then (1:ℝ) else 0) f
  have e1 : ∑ n ∈ I, (if n ∈ B then (1:ℝ) else 0) * f n = ∑ n ∈ I.filter (· ∈ B), f n := by
    rw [sum_filter]; apply sum_congr rfl; intro n _; split_ifs <;> simp
  have e2 : ∑ n ∈ I, (if n ∈ B then (1:ℝ) else 0)^2 = ((I.filter (· ∈ B)).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]; apply sum_congr rfl; intro n _; split_ifs <;> simp
  rw [e1, e2] at this
  exact this

theorem sqrt_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b^2) ≤ √a + b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, mul_nonneg (Real.sqrt_nonneg a) hb]

/-- One block `(i, j)`: Cauchy-Schwarz, the exceptional count `η (Z+1)` and the
second moment give `√η (Z+1) (√β + √(108|C|) β/λ)`. -/
theorem block_bound {C η β lam : ℝ}
    (l51 : ∀ M s a₁ b₁ a₂ b₂ : ℕ, 2 ≤ M → 0 < a₁ → 0 < a₂ →
      (a₁:ℤ)*b₂ - a₂*b₁ ≠ 0 →
      (((Ico s (s+M)).filter fun n =>
          (a₁*n+b₁).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₁*n+b₁ ∧
          (a₂*n+b₂).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₂*n+b₂).card : ℝ)
        ≤ C * M / Real.log M ^ 2 * G ((a₁:ℤ)*a₂*((a₁:ℤ)*b₂ - a₂*b₁)))
    {Pj B : Finset ℕ} {A a n₀ Z : ℕ} (hA : A = 2^a) (hP : ∀ r ∈ Pj, r.Prime ∧ 4 ≤ r)
    (M2 : 2 ≤ Z + 1 - n₀) (small : ((Z + 1 - n₀ : ℕ):ℝ)^(1/100:ℝ) < n₀)
    (lam0 : 0 < lam) (hlam : lam ≤ Real.log (Z + 1 - n₀ : ℕ))
    (card : (Pj.card : ℝ) ≤ β)
    (gsum : ∀ r ∈ Pj, ∑ s ∈ Pj.filter (· ≠ r), G ((s:ℤ) - r) ≤ β)
    (η0 : 0 ≤ η) (bad : (((Icc n₀ Z).filter (· ∈ B)).card : ℝ) ≤ η * (Z+1)) :
    ∑ n ∈ (Icc n₀ Z).filter (· ∈ B), hits Pj A n ≤
      √η * (Z+1) * (√β + √(108*|C|) * β / lam) := by
  set M := Z + 1 - n₀
  have b0 : 0 ≤ β := le_trans (by positivity) card
  have hI : Icc n₀ Z = Ico n₀ (n₀ + M) := by
    ext n; simp only [mem_Icc, mem_Ico, M]; omega
  have sm := second_moment l51 hA hP M2 small card gsum
  rw [← hI] at sm
  have Mle : (M:ℝ) ≤ Z + 1 := by
    have : M ≤ Z + 1 := by omega
    exact_mod_cast this
  have M0 : (0:ℝ) < M := by have : 0 < M := by omega
                            exact_mod_cast this
  have logM : lam^2 ≤ Real.log M ^ 2 := pow_le_pow_left₀ lam0.le hlam 2
  have V : ∑ n ∈ Icc n₀ Z, hits Pj A n ^ 2 ≤
      (Z+1) * (β + (√(108*|C|) * β / lam)^2) := by
    refine sm.trans ?_
    have e : (√(108*|C|) * β / lam)^2 = 108*|C| * β^2/lam^2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [e]
    have t1 : β * M ≤ (Z+1) * β := by nlinarith
    have t2 : 108 * |C| * M / Real.log M ^ 2 * β^2 ≤ (Z+1) * (108*|C| * β^2/lam^2) := by
      have l2 : 0 < lam^2 := by positivity
      rw [div_mul_eq_mul_div, mul_div_assoc']
      have lM : 0 < Real.log M ^ 2 := pow_pos (lam0.trans_le hlam) 2
      rw [div_le_div_iff₀ lM l2]
      have : 108 * |C| * M * β^2 * lam^2 ≤ 108 * |C| * M * β^2 * Real.log M ^ 2 :=
        mul_le_mul_of_nonneg_left logM (by positivity)
      have : 108 * |C| * M * β^2 * Real.log M ^ 2 ≤ (Z+1) * (108*|C| * β^2) * Real.log M ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg (abs_nonneg C) (sq_nonneg β)]
      linarith
    linarith
  refine (block_cs (Icc n₀ Z) B (hits Pj A)).trans ?_
  have Z0 : (0:ℝ) ≤ Z + 1 := by positivity
  calc √(((Icc n₀ Z).filter (· ∈ B)).card : ℝ) * √(∑ n ∈ Icc n₀ Z, hits Pj A n ^ 2)
      ≤ √(η * (Z+1)) * √((Z+1) * (β + (√(108*|C|) * β / lam)^2)) := by
        gcongr
    _ = √η * (Z+1) * √(β + (√(108*|C|) * β / lam)^2) := by
        rw [Real.sqrt_mul η0, Real.sqrt_mul Z0]
        have h := Real.mul_self_sqrt Z0
        calc √η * √((Z:ℝ)+1) * (√((Z:ℝ)+1) * √(β + (√(108*|C|) * β / lam)^2))
            = √η * (√((Z:ℝ)+1) * √((Z:ℝ)+1)) * √(β + (√(108*|C|) * β / lam)^2) := by ring
          _ = _ := by rw [h]
    _ ≤ √η * (Z+1) * (√β + √(108*|C|) * β / lam) := by
        gcongr
        exact sqrt_add_sq_le b0 (by positivity)

/-! ## Exceptional counts on initial segments -/

/-- Dyadic exceptional counts `η X` on `[X, 2X]` for `X₀ ≤ X ≤ x` give
`X₀ + 2ηZ` on `[1, Z]` for every `Z ≤ x`. -/
theorem cumulative {B : Finset ℕ} {x X₀ : ℕ} {η : ℝ} (η0 : 0 ≤ η)
    (h : ∀ X, X₀ ≤ X → X ≤ x → (((Icc X (2*X)).filter (· ∈ B)).card : ℝ) ≤ η * X) :
    ∀ Z, Z ≤ x → (((Icc 1 Z).filter (· ∈ B)).card : ℝ) ≤ X₀ + 2*η*Z := by
  intro Z
  induction Z using Nat.strong_induction_on with
  | ind Z ih =>
    intro Zx
    have trivial : (((Icc 1 Z).filter (· ∈ B)).card : ℝ) ≤ Z := by
      have := (card_filter_le (Icc 1 Z) (· ∈ B)).trans (by simp : (Icc 1 Z).card ≤ Z)
      exact_mod_cast this
    by_cases z1 : Z < X₀
    · have : (Z:ℝ) ≤ X₀ := by exact_mod_cast z1.le
      nlinarith [show (0:ℝ) ≤ Z by positivity]
    by_cases z2 : Z ≤ 2*X₀
    · have sub : (Icc 1 Z).filter (· ∈ B) ⊆
          Icc 1 (X₀-1) ∪ (Icc X₀ (2*X₀)).filter (· ∈ B) := by
        intro n hn
        obtain ⟨hn, hb⟩ := mem_filter.mp hn
        rw [mem_Icc] at hn
        by_cases nx : n < X₀
        · exact mem_union_left _ (mem_Icc.mpr ⟨hn.1, by omega⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hb⟩)
      have c := (card_le_card sub).trans (card_union_le _ _)
      have c1 : ((Icc 1 (X₀-1)).card : ℝ) ≤ X₀ := by
        have : (Icc 1 (X₀-1)).card ≤ X₀ := by simp
        exact_mod_cast this
      have c2 := h X₀ le_rfl (by omega)
      have : (X₀:ℝ) ≤ Z := by exact_mod_cast (not_lt.mp z1)
      have cc : (((Icc 1 Z).filter (· ∈ B)).card : ℝ) ≤ (Icc 1 (X₀-1)).card +
          ((Icc X₀ (2*X₀)).filter (· ∈ B)).card := by exact_mod_cast c
      nlinarith
    · set X := (Z+1)/2
      have XX0 : X₀ ≤ X := by omega
      have Xlt : X - 1 < Z := by omega
      have sub : (Icc 1 Z).filter (· ∈ B) ⊆
          (Icc 1 (X-1)).filter (· ∈ B) ∪ (Icc X (2*X)).filter (· ∈ B) := by
        intro n hn
        obtain ⟨hn, hb⟩ := mem_filter.mp hn
        rw [mem_Icc] at hn
        by_cases nx : n < X
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn.1, by omega⟩, hb⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hb⟩)
      have c := (card_le_card sub).trans (card_union_le _ _)
      have cc : (((Icc 1 Z).filter (· ∈ B)).card : ℝ) ≤ ((Icc 1 (X-1)).filter (· ∈ B)).card +
          ((Icc X (2*X)).filter (· ∈ B)).card := by exact_mod_cast c
      have i1 := ih (X-1) Xlt (by omega)
      have i2 := h X XX0 (by omega)
      have e1 : ((X-1:ℕ):ℝ) = (X:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have e2 : 3*(X:ℝ) - 2 ≤ 2*Z := by
        have : 2*X ≤ Z+1 := by omega
        have : (2*X:ℝ) ≤ Z+1 := by exact_mod_cast this
        have : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
        linarith
      rw [e1] at i1
      nlinarith

/-! ## Lemma 5.2 on one dyadic block of auxiliary primes -/

theorem G_one : G 1 = 1 := by simp [G]

theorem G_two_pow_nat (a : ℕ) : G ((2^a : ℕ) : ℤ) ≤ 3 := by
  have := G_two_pow a
  simpa using this

/-- Lemma 5.2 at `Y = 2^j`, modulus `2^(k+1)`, `C = 2`, `c₀ = 1`: both the size
of the block and the sums of `G(s - r)` are at most
`|K| 3^e 2^j/(2^(k+1) log 2^j)`. -/
theorem block_l52 {K : ℝ} {e : ℕ} {Y₀ : ℝ}
    (hK : ∀ (Y : ℝ) (m c a b z : ℕ), Y₀ ≤ Y → 0 < m → (m:ℝ) ≤ Y^(1/5:ℝ) → 0 < a →
      (z:ℝ) ≤ 2*Y →
      (∑ x ∈ ((Icc 0 ⌊2*Y⌋₊).filter fun x => x ≡ c [MOD m] ∧ (a*x+b).Prime ∧
            1*Y ≤ a*x+b ∧ x ≠ z), G ((x:ℤ) - z))
        ≤ K * Y / (m * Real.log Y) * G a * G m ^ e ∧
      ((((Icc 0 ⌊2*Y⌋₊).filter fun x => x ≡ c [MOD m] ∧ (a*x+b).Prime ∧
            1*Y ≤ a*x+b).card : ℝ)
        ≤ K * Y / (m * Real.log Y) * G a * G m ^ e))
    {j k : ℕ} (j1 : 1 ≤ j) (hY : Y₀ ≤ (2:ℝ)^j) (hm : ((2^(k+1) : ℕ):ℝ) ≤ ((2:ℝ)^j)^(1/5:ℝ)) :
    ((dyadicPrimes j k).card : ℝ) ≤ |K| * 3^e * 2^j / (2^(k+1) * Real.log (2^j)) ∧
    ∀ r ∈ dyadicPrimes j k, ∑ s ∈ (dyadicPrimes j k).filter (· ≠ r), G ((s:ℤ) - r) ≤
      |K| * 3^e * 2^j / (2^(k+1) * Real.log (2^j)) := by
  set Y : ℝ := 2^j
  have Y1 : (2:ℝ) ≤ Y := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) j1
  have logY : 0 < Real.log Y := Real.log_pos (by linarith)
  have conv : ∀ t : ℝ, t ≤ K * Y / (((2^(k+1):ℕ):ℝ) * Real.log Y) * G ((1:ℕ):ℤ) *
      G ((2^(k+1) : ℕ):ℤ) ^ e → t ≤ |K| * 3^e * 2^j / (2^(k+1) * Real.log (2^j)) := by
    intro t ht
    refine ht.trans ?_
    have g1 : G ((1:ℕ):ℤ) = 1 := by simpa using G_one
    rw [g1, mul_one]
    have gm : G ((2^(k+1) : ℕ):ℤ) ^ e ≤ 3^e :=
      pow_le_pow_left₀ (le_trans zero_le_one (one_le_G _)) (G_two_pow_nat _) e
    have q0 : 0 ≤ Y / (((2^(k+1):ℕ):ℝ) * Real.log Y) := by positivity
    have : K * Y / (((2^(k+1):ℕ):ℝ) * Real.log Y) = K * (Y / (((2^(k+1):ℕ):ℝ) * Real.log Y)) := by
      ring
    rw [this]
    have e2 : |K| * 3^e * 2^j / (2^(k+1) * Real.log (2^j)) =
        |K| * (Y / (((2^(k+1):ℕ):ℝ) * Real.log Y)) * 3^e := by
      simp [Y]; ring
    rw [e2]
    have hk : K ≤ |K| := le_abs_self K
    have g0 : 0 ≤ G ((2^(k+1) : ℕ):ℤ) ^ e := pow_nonneg (le_trans zero_le_one (one_le_G _)) e
    calc K * (Y / (((2^(k+1):ℕ):ℝ) * Real.log Y)) * G ((2^(k+1) : ℕ):ℤ) ^ e
        ≤ |K| * (Y / (((2^(k+1):ℕ):ℝ) * Real.log Y)) * G ((2^(k+1) : ℕ):ℤ) ^ e := by gcongr
      _ ≤ _ := by gcongr
  have sub : ∀ x ∈ dyadicPrimes j k, x ∈ (Icc 0 ⌊2*Y⌋₊) ∧ x ≡ 1 [MOD 2^(k+1)] ∧
      (1*x+0).Prime ∧ 1*Y ≤ ((1*x+0 : ℕ):ℝ) := by
    intro x hx
    simp only [dyadicPrimes, mem_filter, mem_Ico] at hx
    obtain ⟨⟨lo, hi⟩, pr, md⟩ := hx
    refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, md, by simpa using pr, ?_⟩
    · apply Nat.le_floor
      have : (x:ℝ) < ((2^(j+1) : ℕ):ℝ) := by exact_mod_cast hi
      push_cast at this; rw [pow_succ] at this; simp only [Y]; linarith
    · have : ((2^j : ℕ):ℝ) ≤ x := by exact_mod_cast lo
      push_cast at this; simpa [Y] using this
  refine ⟨conv _ ((le_trans ?_ (hK Y (2^(k+1)) 1 1 0 0 hY (by positivity) hm one_pos
    (by have : (0:ℝ) ≤ 2*Y := by positivity
        simpa using this)).2)), ?_⟩
  · exact_mod_cast card_le_card fun x hx => by
      obtain ⟨a, b, c, d⟩ := sub x hx
      exact mem_filter.mpr ⟨a, b, c, by simpa using d⟩
  · intro r hr
    have rY : (r:ℝ) ≤ 2*Y := by
      have := (sub r hr).1
      have := (mem_Icc.mp this).2
      have := (Nat.le_floor_iff (by positivity)).mp this
      linarith
    apply conv
    refine le_trans ?_ (hK Y (2^(k+1)) 1 1 0 r hY (by positivity) hm one_pos rY).1
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨hx, ne⟩ := mem_filter.mp hx
      obtain ⟨a, b, c, d⟩ := sub x hx
      exact mem_filter.mpr ⟨a, b, c, by simpa using d, ne⟩
    · intro x _ _; exact le_trans zero_le_one (one_le_G _)

end Young.PrimesReview
