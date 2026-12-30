import Mathlib

/-! Arithmetic of the weight `G n = ∏ p ∣ n, (1 + 4 / p)`. -/

open Finset
namespace Young.Sieve

/-- The weight in the sieve bounds. Note that `G 0 = 1`. -/
noncomputable def G (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + 4 / (p : ℝ))

lemma one_le_factor (p : ℕ) : (1 : ℝ) ≤ 1 + 4 / (p : ℝ) :=
  le_add_of_nonneg_right (by positivity)

@[simp] lemma G_zero : G 0 = 1 := by simp [G]
@[simp] lemma G_one : G 1 = 1 := by simp [G]

lemma one_le_G (n : ℕ) : 1 ≤ G n := Finset.one_le_prod₀ fun p _ => one_le_factor p
lemma G_pos (n : ℕ) : 0 < G n := zero_lt_one.trans_le (one_le_G n)
lemma G_nonneg (n : ℕ) : 0 ≤ G n := (G_pos n).le

lemma G_prime {p : ℕ} (hp : p.Prime) : G p = 1 + 4 / (p : ℝ) := by
  simp [G, hp.primeFactors]

lemma G_mono_primeFactors {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) : G m ≤ G n :=
  prod_le_prod_of_subset_of_one_le₀ h (fun p _ => zero_le_one.trans (one_le_factor p))
    fun p _ _ => one_le_factor p

lemma G_le_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : G m ≤ G n :=
  G_mono_primeFactors (Nat.primeFactors_mono h hn)

/-- `G` depends only on the set of prime divisors. -/
lemma G_pow (n : ℕ) {k : ℕ} (hk : k ≠ 0) : G (n ^ k) = G n := by
  simp [G, Nat.primeFactors_pow n hk]

lemma G_mul_of_coprime {m n : ℕ} (h : m.Coprime n) : G (m * n) = G m * G n := by
  rw [G, h.primeFactors_mul, prod_union h.disjoint_primeFactors, G, G]

theorem G_mul_le (m n : ℕ) : G (m * n) ≤ G m * G n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using one_le_G n
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using one_le_G m
  have hi : 1 ≤ ∏ p ∈ m.primeFactors ∩ n.primeFactors, (1 + 4 / (p : ℝ)) :=
    Finset.one_le_prod₀ fun p _ => one_le_factor p
  have hu := prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors)
    (f := fun p : ℕ => 1 + 4 / (p : ℝ))
  rw [← Nat.primeFactors_mul hm hn] at hu
  change G (m * n) * _ = G m * G n at hu
  rw [← hu]
  exact le_mul_of_one_le_right (G_nonneg _) hi

/-- Powers of two cost at most a factor of three. -/
lemma G_two_pow_mul_le (k n : ℕ) : G (2 ^ k * n) ≤ 3 * G n := by
  refine (G_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (G_nonneg n))
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [G_pow 2 hk, G_prime Nat.prime_two]; norm_num

/-- The arithmetic-geometric mean step for three factors. -/
theorem G_mul_mul_le (a b c : ℕ) :
    G (a * b * c) ≤ (G a ^ 3 + G b ^ 3 + G c ^ 3) / 3 := by
  have h : G (a * b * c) ≤ G a * G b * G c :=
    (G_mul_le _ _).trans (mul_le_mul_of_nonneg_right (G_mul_le a b) (G_nonneg c))
  have ha := G_nonneg a
  have hb := G_nonneg b
  have hc := G_nonneg c
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (G a - G b)) (sq_nonneg (G b - G c)))
      (sq_nonneg (G a - G c)))]

lemma G_le_three_pow (n : ℕ) : G n ≤ 3 ^ #n.primeFactors := by
  rw [G, ← prod_const]
  refine prod_le_prod₀ (fun p _ => zero_le_one.trans (one_le_factor p)) fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : 4 / (p : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- `B ^ ω(n) ≪ n ^ ε` for every fixed `B`. -/
theorem exists_pow_card_primeFactors_le {B : ℝ} (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → B ^ #n.primeFactors ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B)
  refine ⟨B ^ P, by positivity, fun n hn => ?_⟩
  have hp1 : ∀ p ∈ n.primeFactors, (1 : ℝ) ≤ (p : ℝ) ^ ε := fun p hp =>
    Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le) hε.le
  calc B ^ #n.primeFactors = ∏ p ∈ n.primeFactors, B := by simp
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then B else 1) * (p : ℝ) ^ ε := by
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
        split_ifs with h
        · exact le_mul_of_one_le_right (by positivity) (hp1 p hp)
        · simpa using hP p (not_lt.1 h)
    _ = B ^ #{p ∈ n.primeFactors | p < P} * ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ^ ε := by
        rw [prod_mul_distrib, ← prod_filter, prod_const, Nat.cast_prod,
          Real.finsetProd_rpow _ _ fun p _ => Nat.cast_nonneg p]
    _ ≤ B ^ P * (n : ℝ) ^ ε := by
        refine mul_le_mul (pow_le_pow_right₀ hB ?_) (Real.rpow_le_rpow (by positivity) ?_ hε.le)
          (by positivity) (by positivity)
        · calc _ ≤ #(range P) := card_le_card fun p hp => by simp_all
            _ = P := card_range P
        · exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem exists_G_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → G n ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := exists_pow_card_primeFactors_le (B := 3) (by norm_num) hε
  exact ⟨C, hC, fun n hn => (G_le_three_pow n).trans (h n hn)⟩

theorem exists_G_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → G n ^ k ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := exists_pow_card_primeFactors_le (B := 3 ^ k)
    (one_le_pow₀ (by norm_num)) hε
  refine ⟨C, hC, fun n hn => le_trans ?_ (h n hn)⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (G_nonneg n) (G_le_three_pow n) k

theorem summable_G_pow_div_sq (k : ℕ) :
    Summable fun n : ℕ => G n ^ k / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_G_pow_le_rpow k (ε := 1 / 2) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg (G_nonneg n) k) (sq_nonneg _))
    (fun n => ?_) ((Real.summable_nat_rpow (p := -(3 / 2))).2 (by norm_num) |>.mul_left C)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_natCast (n : ℝ) 2,
    ← Real.rpow_add hn']
  rw [show (-(3 / 2) + ((2 : ℕ) : ℝ) : ℝ) = 1 / 2 by norm_num]
  exact h n hn

/-! ### Expansion over squarefree divisors -/

/-- The coefficient of `e` in the expansion of `G ^ J`. -/
noncomputable def coeff (J e : ℕ) : ℝ := ∏ p ∈ e.primeFactors, ((1 + 4 / (p : ℝ)) ^ J - 1)

lemma coeff_nonneg (J e : ℕ) : 0 ≤ coeff J e :=
  prod_nonneg fun p _ => sub_nonneg.2 (one_le_pow₀ (one_le_factor p))

theorem G_pow_eq_sum (J : ℕ) {n : ℕ} (hn : n ≠ 0) :
    G n ^ J = ∑ e ∈ n.divisors with Squarefree e, coeff J e := by
  have h : G n ^ J = ∏ p ∈ n.primeFactors, (1 + ((1 + 4 / (p : ℝ)) ^ J - 1)) := by
    simp [G, prod_pow]
  rw [h, prod_one_add]
  symm
  have hs : ∀ s ∈ n.primeFactors.powerset, ∀ p ∈ s, p.Prime := fun s hs p hp =>
    Nat.prime_of_mem_primeFactors (mem_powerset.1 hs hp)
  refine sum_nbij' Nat.primeFactors (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, Nat.mem_divisors] at he
    exact mem_powerset.2 (Nat.primeFactors_mono he.1.1 hn)
  · intro s h
    have hd := (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.1 h)).trans
      (Nat.prod_primeFactors_dvd n)
    refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd, hn⟩, ?_⟩
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.1 <|
        (Nat.coprime_primes (hs s h p hp) (hs s h q hq)).2 hpq)
      fun p hp => (hs s h p hp).prime.squarefree
  · intro e he
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.1 he).2
  · intro s h
    exact Nat.primeFactors_prod (hs s h)
  · intro e _
    rfl

lemma one_add_pow_le (J : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) :
    (1 + t) ^ J ≤ 1 + 5 ^ J * t := by
  induction J with
  | zero => simpa using h0
  | succ J ih =>
    have h5 : (1 : ℝ) ≤ 5 ^ J := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + t),
      mul_nonneg (mul_nonneg (zero_le_one.trans h5) h0) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h5) h0]

/-- The coefficients are at most `A ^ ω(e) / e` with `A = 4 * 5 ^ J`. -/
theorem coeff_le (J : ℕ) {e : ℕ} (he : Squarefree e) :
    coeff J e ≤ (4 * 5 ^ J) ^ #e.primeFactors / e := by
  have h : ((4 * 5 ^ J : ℝ)) ^ #e.primeFactors / e
      = ∏ p ∈ e.primeFactors, (4 * 5 ^ J / (p : ℝ)) := by
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree he]
  rw [h]
  refine prod_le_prod₀ (fun p _ => sub_nonneg.2 (one_le_pow₀ (one_le_factor p))) fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have := one_add_pow_le J (t := 4 / (p : ℝ)) (by positivity)
    (by rw [div_le_iff₀ (by linarith)]; linarith)
  calc _ ≤ 5 ^ J * (4 / (p : ℝ)) := by linarith
    _ = _ := by ring

/-! ### The sum over the expansion variable -/

lemma gcd_eq_prod (m : ℕ) {e : ℕ} (he : Squarefree e) :
    m.gcd e = ∏ p ∈ e.primeFactors, m.gcd p := by
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      m.gcd (∏ p ∈ s, p) = ∏ p ∈ s, m.gcd p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      intro hs
      have hc : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes (hs a (mem_insert_self _ _)) (hs p (mem_insert_of_mem hp))).2
          fun h => ha (h ▸ hp)
      rw [prod_insert ha, prod_insert ha, hc.gcd_mul,
        ih fun p hp => hs p (mem_insert_of_mem hp)]
  rw [← key _ fun p => Nat.prime_of_mem_primeFactors, Nat.prod_primeFactors_of_squarefree he]

/-- The Euler product bound for the sum over `e`, uniform in the modulus `m`
and in the finite set of squarefree `e`. -/
theorem exists_sum_gcd_le (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ S : Finset ℕ, (∀ e ∈ S, Squarefree e) →
      ∑ e ∈ S, (A : ℝ) ^ #e.primeFactors * G e * (m.gcd e : ℝ) / (e : ℝ) ^ 2
        ≤ C * G m ^ (3 * A) := by
  have hsum : Summable fun p : ℕ => (3 * A : ℝ) * (1 / (p : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  refine ⟨Real.exp (∑' p : ℕ, (3 * A : ℝ) * (1 / (p : ℝ) ^ 2)), Real.exp_pos _,
    fun m hm S hS => ?_⟩
  let g : ℕ → ℝ := fun p => A * (1 + 4 / (p : ℝ)) * (m.gcd p : ℝ) / (p : ℝ) ^ 2
  let T : Finset ℕ := S.biUnion Nat.primeFactors
  have hT : ∀ p ∈ T, p.Prime := fun p hp => by
    obtain ⟨e, _, h⟩ := mem_biUnion.1 hp
    exact Nat.prime_of_mem_primeFactors h
  have hg : ∀ p, 0 ≤ g p := fun p => by positivity
  have hterm : ∀ e ∈ S, (A : ℝ) ^ #e.primeFactors * G e * (m.gcd e : ℝ) / (e : ℝ) ^ 2
      = ∏ p ∈ e.primeFactors, g p := by
    intro e he
    have h2 : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hS e he)]
    simp only [g]
    rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib, prod_const, prod_pow, ← h2,
      gcd_eq_prod m (hS e he), Nat.cast_prod]
    rfl
  have hinj : Set.InjOn Nat.primeFactors (S : Set ℕ) := fun a ha b hb h => by
    rw [← Nat.prod_primeFactors_of_squarefree (hS a ha),
      ← Nat.prod_primeFactors_of_squarefree (hS b hb), h]
  have hfac : ∀ p ∈ T, 1 + g p ≤ Real.exp ((3 * A : ℝ) * (1 / (p : ℝ) ^ 2)) *
      (if p ∣ m then (1 + 4 / (p : ℝ)) ^ (3 * A) else 1) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hT p hp).two_le
    have h0 : (0 : ℝ) < p := by linarith
    have h3 : 1 + 4 / (p : ℝ) ≤ 3 := by
      have : 4 / (p : ℝ) ≤ 2 := by rw [div_le_iff₀ h0]; linarith
      linarith
    split_ifs with hd
    · have hgp : g p ≤ (3 * A : ℕ) * (4 / (p : ℝ)) := by
        simp only [g]
        rw [Nat.gcd_eq_right hd]
        calc _ = (1 + 4 / (p : ℝ)) * (A * (1 / p)) := by field_simp
          _ ≤ 3 * (A * (1 / p)) := by gcongr
          _ ≤ 3 * (A * (4 / p)) := by gcongr; norm_num
          _ = _ := by push_cast; ring
      have hb := one_add_mul_le_pow (a := 4 / (p : ℝ))
        (by linarith [show 0 ≤ 4 / (p : ℝ) by positivity]) (3 * A)
      calc 1 + g p ≤ (1 + 4 / (p : ℝ)) ^ (3 * A) := by linarith
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
    · have hgp : g p ≤ (3 * A : ℝ) * (1 / (p : ℝ) ^ 2) := by
        simp only [g]
        rw [((hT p hp).coprime_iff_not_dvd.2 hd).symm.gcd_eq_one]
        calc _ = (1 + 4 / (p : ℝ)) * (A * (1 / (p : ℝ) ^ 2)) := by push_cast; ring
          _ ≤ 3 * (A * (1 / (p : ℝ) ^ 2)) := by gcongr
          _ = _ := by ring
      rw [mul_one]
      linarith [Real.add_one_le_exp ((3 * A : ℝ) * (1 / (p : ℝ) ^ 2))]
  calc _ = ∑ e ∈ S, ∏ p ∈ e.primeFactors, g p := sum_congr rfl hterm
    _ = ∑ s ∈ S.image Nat.primeFactors, ∏ p ∈ s, g p :=
        (sum_image (f := fun s : Finset ℕ => ∏ p ∈ s, g p) hinj).symm
    _ ≤ ∑ s ∈ T.powerset, ∏ p ∈ s, g p := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => prod_nonneg fun p _ => hg p
        intro s hs
        obtain ⟨e, he, rfl⟩ := mem_image.1 hs
        exact mem_powerset.2 (subset_biUnion_of_mem Nat.primeFactors he)
    _ = ∏ p ∈ T, (1 + g p) := (prod_one_add _).symm
    _ ≤ _ := prod_le_prod₀ (fun p _ => by linarith [hg p]) hfac
    _ = Real.exp (∑ p ∈ T, (3 * A : ℝ) * (1 / (p : ℝ) ^ 2)) *
          ∏ p ∈ T with p ∣ m, (1 + 4 / (p : ℝ)) ^ (3 * A) := by
        rw [prod_mul_distrib, ← Real.exp_sum, prod_filter]
    _ ≤ _ := by
        refine mul_le_mul (Real.exp_le_exp.2 (hsum.sum_le_tsum _ fun p _ => by positivity)) ?_
          (by positivity) (Real.exp_pos _).le
        rw [G, ← prod_pow]
        refine prod_le_prod_of_subset_of_one_le₀ (fun p hp => ?_) (fun p _ => by positivity)
          fun p _ _ => one_le_pow₀ (one_le_factor p)
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        exact Nat.mem_primeFactors.2 ⟨hT p h1, h2, hm.ne'⟩

end Young.Sieve
