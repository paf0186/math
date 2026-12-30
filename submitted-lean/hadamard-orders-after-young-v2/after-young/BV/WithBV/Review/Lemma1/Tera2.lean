/- Source: claude-young-review, Review/Lemma1/Tera2.lean. -/
import WithBV.Review.Lemma1.Tera

/-!
# From Teravainen's norm to Gowers averages on `Z/P`

* `cubeProd_phase`: linear phases drop out of cube products (`k >= 2`),
  LEMMA1.md Lemma 3.1.
* `gS_nonneg`, `gS_le_one`: `0 <= gS k F` for `k >= 1`, and `gS k F <= 1`
  when `|F| <= 1`.
* `gS_sub_le`: Gowers averages change by at most
  `2^k B^(2^k) E|F - F'|` (LEMMA1.md Lemma 3.4 on `Z/P`).
* `tera_gS`: Teravainen's bound `||f||_{U^k(I)} <= c` gives
  `gS k (f 1_I) <= c^(2^k)` on `Z/P` for `P` large.
-/

open Finset Real ComplexConjugate

namespace Review.Lemma1

/-- The lifted function `u |-> f(val u)` on `Z/P`. -/
noncomputable def lift (P : ℕ) (f : ℤ → ℂ) : ZMod P → ℂ := fun u => f (u.val : ℤ)

/-- Linear phase `e(beta n)`. -/
noncomputable def ph (β : ℝ) (n : ℤ) : ℂ := Complex.exp (2 * π * Complex.I * (β * n))

theorem dlt_mul_ph {A : Type*} [AddCommGroup A] (f : A → ℂ) (φ : A → ℂ) (h0 : A) (x : A) :
    (fun x => f x * φ x) x * conj ((fun x => f x * φ x) (x + h0)) =
      (f x * conj (f (x + h0))) * (φ x * conj (φ (x + h0))) := by
  simp only [map_mul]; ring

theorem ph_dlt (β : ℝ) (x h0 : ℤ) : ph β x * conj (ph β (x + h0)) = ph β (-h0) := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_add, map_intCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem ph_norm (β : ℝ) (n : ℤ) : ph β n * conj (ph β n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold ph
  rw [Complex.norm_exp]
  simp

/-- Lemma 3.1: linear phases drop out of cube products for `k >= 2`. -/
theorem cubeProd_phase {k : ℕ} (f : ℤ → ℂ) (β : ℝ) (n : ℤ) (h : Fin (k + 2) → ℤ) :
    cubeProd (fun x => f x * ph β x) n h = cubeProd f n h := by
  rw [← Fin.cons_self_tail h, cubeProd_cons, cubeProd_cons]
  rw [← Fin.cons_self_tail (Fin.tail h), cubeProd_cons, cubeProd_cons]
  congr 1
  funext x
  simp only [map_mul, Complex.conj_conj]
  set t := Fin.tail h 0
  have A := ph_dlt β x (h 0)
  have Bq := ph_dlt β (x + t) (h 0)
  have Bc : conj (ph β (x + t)) * ph β (x + t + h 0) = conj (ph β (-h 0)) := by
    have := congrArg conj Bq; simpa [map_mul, Complex.conj_conj] using this
  have Cn := ph_norm β (-h 0)
  set RHS := f x * conj (f (x + h 0)) * (conj (f (x + t)) * f (x + t + h 0))
  linear_combination (RHS * (conj (ph β (x + t)) * ph β (x + t + h 0))) * A +
    (RHS * ph β (-h 0)) * Bc + RHS * Cn

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem gS_nonneg (m : ℕ) (F : G → ℂ) : 0 ≤ (gS (m + 1) F).re := by
  have := box m F (fun _ _ => 1) (fun _ _ => by simp) (fun _ _ _ => rfl)
  exact le_trans (by positivity) this

omit [DecidableEq G] in
theorem norm_cubeProd_le {k : ℕ} (F : G → ℂ) (hF : ∀ u, ‖F u‖ ≤ 1) (n : G) (h : Fin k → G) :
    ‖cubeProd F n h‖ ≤ 1 := by
  unfold cubeProd
  rw [norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
  unfold cj; split_ifs <;> simp [hF]

omit [DecidableEq G] in
theorem norm_avg_le_one {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖avg f‖ ≤ 1 :=
  (norm_avg_le f).trans ((ravg_mono hf).trans (ravg_const 1).le)

omit [DecidableEq G] in
theorem gS_le_one (k : ℕ) (F : G → ℂ) (hF : ∀ u, ‖F u‖ ≤ 1) : (gS k F).re ≤ 1 := by
  have : Nonempty G := ⟨0⟩
  rw [gS_eq_cube]
  refine (Complex.re_le_norm _).trans (norm_avg_le_one _ fun n => norm_avg_le_one _ fun h => ?_)
  exact norm_cubeProd_le F hF n h

/-- `|prod a - prod b| <= B^|s| sum |a - b|` for `|a|, |b| <= B`, `B >= 1`. -/
theorem norm_prod_sub_prod {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (B : ℝ) (hB : 1 ≤ B)
    (ha : ∀ i, ‖a i‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ B ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, card_insert_of_notMem hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    have pa : ‖∏ j ∈ s, a j‖ ≤ B ^ s.card := by
      rw [norm_prod]
      calc ∏ j ∈ s, ‖a j‖ ≤ ∏ _j ∈ s, B :=
            prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ha j
        _ = B ^ s.card := prod_const B
    have B0 : 0 ≤ B := by linarith
    have Bs : 1 ≤ B ^ s.card := one_le_pow₀ hB
    have S0 : 0 ≤ ∑ j ∈ s, ‖a j - b j‖ := sum_nonneg fun _ _ => norm_nonneg _
    calc ‖(a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)‖
        ≤ ‖a i - b i‖ * B ^ s.card + B * (B ^ s.card * ∑ j ∈ s, ‖a j - b j‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left pa (norm_nonneg _)
          · rw [norm_mul]; exact mul_le_mul (hb i) ih (norm_nonneg _) B0
      _ ≤ B ^ (s.card + 1) * (‖a i - b i‖ + ∑ j ∈ s, ‖a j - b j‖) := by
          rw [pow_succ]
          have : ‖a i - b i‖ * B ^ s.card ≤ ‖a i - b i‖ * (B ^ s.card * B) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            nlinarith
          nlinarith

omit [AddCommGroup G] [DecidableEq G] in
theorem ravg_mul_left (c : ℝ) (f : G → ℝ) : (ravg fun x => c * f x) = c * ravg f := by
  unfold ravg; rw [← mul_sum]; ring

omit [AddCommGroup G] [DecidableEq G] in
theorem ravg_sum {ι : Type*} (s : Finset ι) (g : ι → G → ℝ) :
    (ravg fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, ravg (g i) := by
  unfold ravg; rw [sum_comm, mul_sum]

/-- Lemma 3.4 on `Z/P`: Gowers averages move by at most `2^k B^(2^k) E|F - F'|`. -/
theorem gS_sub_le (k : ℕ) (F F' : G → ℂ) (B : ℝ) (hB : 1 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B)
    (hF' : ∀ u, ‖F' u‖ ≤ B) :
    ‖gS k F - gS k F'‖ ≤ 2 ^ k * B ^ (2 ^ k) * ravg fun u => ‖F u - F' u‖ := by
  have : Nonempty G := ⟨0⟩
  rw [gS_eq_cube, gS_eq_cube]
  have hcj : ∀ {k : ℕ} (ω : Fin k → Bool) (z : ℂ), ‖cj ω z‖ = ‖z‖ := by
    intro k ω z; unfold cj; split_ifs <;> simp
  have hcjs : ∀ {k : ℕ} (ω : Fin k → Bool) (a b : ℂ), ‖cj ω a - cj ω b‖ = ‖a - b‖ := by
    intro k ω a b; unfold cj; split_ifs
    · rw [← map_sub, Complex.norm_conj]
    · rfl
  -- pointwise bound for cube products
  have pt : ∀ (n : G) (h : Fin k → G), ‖cubeProd F n h - cubeProd F' n h‖ ≤
      B ^ (2 ^ k) * ∑ ω : Fin k → Bool, ‖F (vtx n h ω) - F' (vtx n h ω)‖ := by
    intro n h
    unfold cubeProd
    have := norm_prod_sub_prod univ (fun ω => cj ω (F (vtx n h ω))) (fun ω => cj ω (F' (vtx n h ω)))
      B hB (fun ω => by rw [hcj]; exact hF _) (fun ω => by rw [hcj]; exact hF' _)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    simpa only [hcjs] using this
  -- average of each vertex term is the average of |F - F'|
  have vtx_avg : ∀ ω : Fin k → Bool, (ravg fun n : G => ravg fun h : Fin k → G =>
      ‖F (vtx n h ω) - F' (vtx n h ω)‖) = ravg fun u => ‖F u - F' u‖ := by
    intro ω
    unfold ravg
    rw [← mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ h : Fin k → G, ∑ n : G, ‖F (vtx n h ω) - F' (vtx n h ω)‖ = ∑ u, ‖F u - F' u‖ :=
      fun h => Fintype.sum_equiv (Equiv.addRight (∑ i, if ω i then h i else (0 : G))) _ _
        (fun n => by simp [vtx])
    simp only [← mul_sum, this, sum_const, card_univ, nsmul_eq_mul]
    have c0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have c1 : (Fintype.card (Fin k → G) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  -- assemble
  have e : (avg fun n : G => avg fun h : Fin k → G => cubeProd F n h) -
      (avg fun n : G => avg fun h : Fin k → G => cubeProd F' n h) =
      avg fun n : G => avg fun h : Fin k → G => cubeProd F n h - cubeProd F' n h := by
    unfold avg; simp only [mul_sum, ← sum_sub_distrib, mul_sub]
  rw [e]
  calc ‖avg fun n : G => avg fun h : Fin k → G => cubeProd F n h - cubeProd F' n h‖
      ≤ ravg fun n : G => ravg fun h : Fin k → G => ‖cubeProd F n h - cubeProd F' n h‖ :=
        (norm_avg_le _).trans (ravg_mono fun n => norm_avg_le _)
    _ ≤ ravg fun n : G => ravg fun h : Fin k → G =>
          B ^ (2 ^ k) * ∑ ω : Fin k → Bool, ‖F (vtx n h ω) - F' (vtx n h ω)‖ :=
        ravg_mono fun n => ravg_mono fun h => pt n h
    _ = B ^ (2 ^ k) * ∑ ω : Fin k → Bool, (ravg fun n : G => ravg fun h : Fin k → G =>
          ‖F (vtx n h ω) - F' (vtx n h ω)‖) := by
        simp only [ravg_mul_left, ravg_sum]
    _ = 2 ^ k * B ^ (2 ^ k) * ravg fun u => ‖F u - F' u‖ := by
        simp only [vtx_avg, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- The integer Gowers sum is `P^(k+1)` times the `Z/P` Gowers average. -/
theorem gZ_eq {P N k : ℕ} [Fact P.Prime] (g : ℤ → ℂ) (hg : ∀ n, g n ≠ 0 → 0 ≤ n ∧ n < N)
    (hP : (k + 1) * N ≤ P) (h2N : 2 * N ≤ P) :
    gZ k g = ((P : ℂ) ^ (k + 1)) * gS k (lift P g) := by
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : P.Prime).ne_zero
  rw [gS_eq_cube]
  unfold gZ
  rw [← cube_lift (P := P) (N := N) g hg hP h2N]
  unfold avg lift
  simp only [mul_sum, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  refine sum_congr rfl fun n _ => sum_congr rfl fun h _ => ?_
  push_cast
  field_simp
  ring

theorem cubeProd_01 {A : Type*} [AddCommMonoid A] {k : ℕ} (g : A → ℂ)
    (hg : ∀ u, g u = 0 ∨ g u = 1) (n : A) (h : Fin k → A) :
    cubeProd g n h = 0 ∨ cubeProd g n h = 1 := by
  unfold cubeProd
  induction (univ : Finset (Fin k → Bool)) using Finset.induction_on with
  | empty => right; simp
  | insert ω s hω ih =>
    rw [prod_insert hω]
    have : cj ω (g (vtx n h ω)) = 0 ∨ cj ω (g (vtx n h ω)) = 1 := by
      unfold cj; rcases hg (vtx n h ω) with e | e <;> rw [e] <;> split_ifs <;> simp
    rcases this with e | e <;> rcases ih with f | f <;> simp [e, f]

/-- Teravainen's interval norm bound gives a bound for the `Z/P` Gowers average. -/
theorem tera_gS {P N k : ℕ} [Fact P.Prime] (f : ℤ → ℂ) (X H c : ℝ) (hc : 0 ≤ c)
    (hI : ∀ n : ℤ, X < n ∧ (n : ℝ) ≤ X + H → 0 ≤ n ∧ n < N)
    (hne : ∃ n : ℤ, X < n ∧ (n : ℝ) ≤ X + H)
    (hP : (k + 2) * N ≤ P) (h2N : 2 * N ≤ P) (hb : normI (k + 1) X H f ≤ c) :
    (gS (k + 1) (lift P (fun n => f n * ind X H n))).re ≤ c ^ (2 ^ (k + 1)) := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have supp_ind : ∀ n, ind X H n ≠ 0 → 0 ≤ n ∧ n < N := by
    intro n hn; unfold ind at hn; split_ifs at hn with h
    · exact hI n h
    · exact absurd rfl hn
  have supp_f : ∀ n, f n * ind X H n ≠ 0 → 0 ≤ n ∧ n < N := fun n hn =>
    supp_ind n (right_ne_zero_of_mul hn)
  have ea := gZ_eq (P := P) (N := N) (k := k + 1) _ supp_f hP h2N
  have eb := gZ_eq (P := P) (N := N) (k := k + 1) _ supp_ind hP h2N
  set A := (gS (k + 1) (lift P (fun n => f n * ind X H n))).re
  set Bq := (gS (k + 1) (lift P (ind X H))).re
  have hPk : ((P : ℂ) ^ (k + 2)) = (((P : ℝ) ^ (k + 2) : ℝ) : ℂ) := by push_cast; rfl
  have a_eq : (gZ (k + 1) fun n => f n * ind X H n).re = (P : ℝ) ^ (k + 2) * A := by
    rw [ea, hPk, Complex.re_ofReal_mul]
  have b_eq : (gZ (k + 1) (ind X H)).re = (P : ℝ) ^ (k + 2) * Bq := by
    rw [eb, hPk, Complex.re_ofReal_mul]
  have A0 : 0 ≤ A := gS_nonneg k _
  have B1 : Bq ≤ 1 := gS_le_one _ _ fun u => by
    unfold lift ind; split_ifs <;> simp
  -- Bq > 0: the configuration at a point of I with h = 0 contributes
  have Bpos : 0 < Bq := by
    obtain ⟨n0, hn0⟩ := hne
    have hn0' := hI n0 hn0
    simp only [Bq]
    rw [gS_eq_cube, re_avg]
    have term : ∀ (n : ZMod P) (h : Fin (k + 1) → ZMod P),
        0 ≤ (cubeProd (lift P (ind X H)) n h).re := by
      intro n h
      rcases cubeProd_01 (lift P (ind X H)) (fun u => by unfold lift ind; split_ifs <;> simp) n h
        with e | e <;> rw [e] <;> simp
    have inner : ∀ n : ZMod P, 0 ≤ (avg fun h : Fin (k + 1) → ZMod P =>
        cubeProd (lift P (ind X H)) n h).re := by
      intro n; rw [re_avg]; unfold ravg
      exact mul_nonneg (by positivity) (sum_nonneg fun h _ => term n h)
    unfold ravg
    apply mul_pos (by positivity)
    refine lt_of_lt_of_le ?_ (single_le_sum (fun n _ => inner n) (mem_univ ((n0 : ℤ) : ZMod P)))
    rw [re_avg]; unfold ravg
    apply mul_pos (by positivity)
    refine lt_of_lt_of_le ?_ (single_le_sum (fun h _ => term _ h) (mem_univ (fun _ => 0)))
    have : cubeProd (lift P (ind X H)) ((n0 : ℤ) : ZMod P)
        (fun _ : Fin (k + 1) => (0 : ZMod P)) = 1 := by
      unfold cubeProd
      refine prod_eq_one fun ω _ => ?_
      have v : vtx ((n0 : ℤ) : ZMod P) (fun _ : Fin (k + 1) => (0 : ZMod P)) ω = (n0 : ZMod P) := by
        simp [vtx]
      rw [v]
      have val : (((n0 : ZMod P).val : ℕ) : ℤ) = n0 := by
        rw [ZMod.val_intCast]
        have h3 : (N : ℤ) ≤ P := by exact_mod_cast (show N ≤ P by omega)
        exact Int.emod_eq_of_lt hn0'.1 (by linarith [hn0'.2])
      simp only [lift, val, ind, if_pos hn0]
      unfold cj; split_ifs <;> simp
    rw [this]; simp
  have hBz : 0 < (gZ (k + 1) (ind X H)).re := by rw [b_eq]; positivity
  have hAz : 0 ≤ (gZ (k + 1) fun n => f n * ind X H n).re := by rw [a_eq]; positivity
  -- unwind the normalized norm
  unfold normI at hb
  set e : ℝ := 1 / 2 ^ (k + 1)
  have he : 0 < e := by positivity
  set a := (gZ (k + 1) fun n => f n * ind X H n).re
  set b := (gZ (k + 1) (ind X H)).re
  have hbe : 0 < b ^ e := rpow_pos_of_pos hBz e
  have h1 : a ^ e ≤ c * b ^ e := by rwa [div_le_iff₀ hbe] at hb
  have h2 : (a ^ e) ^ (2 ^ (k + 1) : ℕ) ≤ (c * b ^ e) ^ (2 ^ (k + 1) : ℕ) :=
    pow_le_pow_left₀ (rpow_nonneg hAz e) h1 _
  have pe : ∀ x : ℝ, 0 ≤ x → (x ^ e) ^ (2 ^ (k + 1) : ℕ) = x := by
    intro x hx
    rw [← rpow_natCast, ← rpow_mul hx]
    simp [e]
  rw [mul_pow, pe a hAz, pe b hBz.le] at h2
  rw [a_eq, b_eq] at h2
  have : A ≤ c ^ (2 ^ (k + 1)) * Bq := by
    have hp : 0 < (P : ℝ) ^ (k + 2) := by positivity
    nlinarith
  calc A ≤ c ^ (2 ^ (k + 1)) * Bq := this
    _ ≤ c ^ (2 ^ (k + 1)) * 1 := mul_le_mul_of_nonneg_left B1 (by positivity)
    _ = _ := mul_one _

end Review.Lemma1
