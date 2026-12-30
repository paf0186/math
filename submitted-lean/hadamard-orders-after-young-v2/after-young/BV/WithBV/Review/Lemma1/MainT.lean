/- Source: claude-young-review, Review/Lemma1/MainT.lean. -/
import WithBV.Review.Lemma1.Main

/-!
# The main term of the 18-form sums with Cramer weights

`cong` is periodic modulo `2 Delta`, its period average is at most
`1/(2 Delta^6)`, and the box sum with periodic local weights equals the region
count times `2^18 E[cong] prod_{3 <= p <= R} Ealm p (S_p)`, up to an error
bounded by the region's symmetric differences.
-/

open Finset Real

namespace Review.Lemma1

open Review.Almost

/-- Coefficients of `kap`. -/
def κc : Fin 11 → Fin 7 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
    ![-1, 0, 0, 1, 0, 0, 0], ![-1, 0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0, 1, 0],
    ![-1, 0, 0, 0, 0, 0, 1], ![0, -1, 1, 1, 0, 0, 0], ![0, -1, 1, 0, 1, 0, 0],
    ![0, -1, 1, 0, 0, 1, 0], ![0, -1, 1, 0, 0, 0, 1]]

theorem kap_lin (c : Fin 11) (x : Fin 7 → ℤ) :
    kap c x = ∑ k, κc c k * x k - (if c = 0 then 1 else 0) := by
  fin_cases c <;> simp [kap, κc, Fin.sum_univ_seven] <;> ring

theorem kap_diff (c : Fin 11) (x : Fin 7 → ℤ) (q : ℤ) :
    q ∣ kap c x - kap c (fun k => x k % q) := by
  rw [kap_lin, kap_lin, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  apply dvd_sum; intro k _
  rw [← mul_sub, Int.emod_def, sub_sub_cancel]
  exact Dvd.dvd.mul_left (dvd_mul_right _ _) _

theorem mc_dvd (Δ : ℕ) (c : Fin 11) : ((mc Δ c : ℕ) : ℤ) ∣ ((2 * Δ : ℕ) : ℤ) := by
  fin_cases c <;> simp [mc] <;> norm_cast <;> first | exact dvd_mul_right 2 Δ | exact dvd_mul_left Δ 2 | rfl

theorem cong_per (Δ : ℕ) : Per (2 * Δ) (cong Δ) := by
  intro x
  rw [cong_eq, cong_eq]
  congr 1
  apply propext
  refine forall_congr' fun c => ?_
  have h := (mc_dvd Δ c).trans (kap_diff c x ((2 * Δ : ℕ) : ℤ))
  push_cast at h ⊢
  constructor
  · intro h1; have := dvd_sub h1 h; rwa [sub_sub_cancel] at this
  · intro h1; have := dvd_add h1 h; rwa [add_sub_cancel] at this

/-- The box split over any finite set of integers. -/
theorem box_split_S {β : Type*} [CommRing β] (S : Finset ℤ) (A : ℤ → ℤ → ℤ → β)
    (B : Fin 4 → ℤ → ℤ → ℤ → ℤ → β) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 7 => S),
        A (x 0) (x 1) (x 2) * ∏ i : Fin 4, B i (x 0) (x 1) (x 2) (x (vi i)) =
      ∑ L ∈ S, ∑ L' ∈ S, ∑ h ∈ S, A L L' h * ∏ i : Fin 4, ∑ v ∈ S, B i L L' h v := by
  rw [sum_box_cons]; refine sum_congr rfl fun L _ => ?_
  rw [sum_box_cons]; refine sum_congr rfl fun L' _ => ?_
  rw [sum_box_cons]; refine sum_congr rfl fun h _ => ?_
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rfl

/-- The period sum of `cong` is at most `64 Delta`. -/
theorem cong_sum_le (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∑ t ∈ perBox (2 * Δ), (cong Δ t).re ≤ 64 * Δ := by
  classical
  set S : Finset ℤ := Ico 0 ((2 * Δ : ℕ) : ℤ)
  set Bf : (Fin 7 → ℤ) → ℝ := fun t =>
    (if ((2 * Δ : ℕ) : ℤ) ∣ t 1 - t 0 then 1 else 0) * (if ((Δ : ℕ) : ℤ) ∣ t 2 - 0 then 1 else 0) *
      ∏ i : Fin 4, (if ((Δ : ℕ) : ℤ) ∣ t (vi i) - t 0 then 1 else 0)
  have le : ∀ t, (cong Δ t).re ≤ Bf t := by
    intro t
    rw [cong_eq]
    split_ifs with hc
    · have c1 := hc 1; have c2 := hc 2
      simp only [mc, kap] at c1 c2
      simp at c1 c2
      have cv : ∀ i : Fin 4, ((Δ : ℕ) : ℤ) ∣ t (vi i) - t 0 := by
        intro i
        have := hc (⟨3 + i.val, by omega⟩ : Fin 11)
        fin_cases i <;> simpa [mc, kap, vi] using this
      have e1 : ((2 * Δ : ℕ) : ℤ) ∣ t 1 - t 0 := by
        rw [dvd_sub_comm]; push_cast; exact c1
      simp only [Bf, if_pos e1, if_pos (show ((Δ : ℕ) : ℤ) ∣ t 2 - 0 by rw [sub_zero]; exact c2),
        if_pos (cv _), prod_const_one, mul_one]
      simp
    · simp only [Complex.zero_re]
      positivity
  calc ∑ t ∈ perBox (2 * Δ), (cong Δ t).re ≤ ∑ t ∈ perBox (2 * Δ), Bf t := sum_le_sum fun t _ => le t
    _ = ∑ L ∈ S, ∑ L' ∈ S, ∑ h ∈ S,
          ((if ((2 * Δ : ℕ) : ℤ) ∣ L' - L then 1 else 0) * (if ((Δ : ℕ) : ℤ) ∣ h - 0 then 1 else 0)) *
            ∏ _i : Fin 4, ∑ v ∈ S, (if ((Δ : ℕ) : ℤ) ∣ v - L then (1 : ℝ) else 0) := by
        unfold perBox
        rw [← box_split_S S (fun L L' h => (if ((2 * Δ : ℕ) : ℤ) ∣ L' - L then (1 : ℝ) else 0) *
          (if ((Δ : ℕ) : ℤ) ∣ h - 0 then 1 else 0))
          (fun _ L _ _ v => if ((Δ : ℕ) : ℤ) ∣ v - L then (1 : ℝ) else 0)]
    _ ≤ ∑ _L ∈ S, (1 : ℝ) * 2 * 2 ^ 4 := by
        refine sum_le_sum fun L _ => ?_
        have hS1 : S = Ico 0 (((1 * (2 * Δ)) : ℕ) : ℤ) := by simp [S]
        have hS2 : S = Ico 0 (((2 * Δ) : ℕ) : ℤ) := rfl
        have a1 : ∑ L' ∈ S, (if ((2 * Δ : ℕ) : ℤ) ∣ L' - L then (1 : ℝ) else 0) ≤ 1 := by
          have := ap_count 1 (2 * Δ) (by omega) L
          rw [← hS1] at this; exact_mod_cast this
        have a2 : ∀ c : ℤ, ∑ v ∈ S, (if ((Δ : ℕ) : ℤ) ∣ v - c then (1 : ℝ) else 0) ≤ 2 := by
          intro c
          have := ap_count 2 Δ hΔ c
          rw [show ((2 * Δ : ℕ) : ℤ) = ((2 * Δ : ℕ) : ℤ) from rfl] at this
          exact_mod_cast this
        have n1 : ∀ c : ℤ, 0 ≤ ∑ v ∈ S, (if ((Δ : ℕ) : ℤ) ∣ v - c then (1 : ℝ) else 0) :=
          fun c => sum_nonneg fun v _ => by split_ifs <;> norm_num
        have p4 : ∏ _i : Fin 4, ∑ v ∈ S, (if ((Δ : ℕ) : ℤ) ∣ v - L then (1 : ℝ) else 0) ≤ 2 ^ 4 := by
          calc ∏ _i : Fin 4, ∑ v ∈ S, (if ((Δ : ℕ) : ℤ) ∣ v - L then (1 : ℝ) else 0)
              ≤ ∏ _i : Fin 4, (2 : ℝ) := prod_le_prod₀ (fun _ _ => n1 L) fun _ _ => a2 L
            _ = 2 ^ 4 := by simp
        simp only [mul_assoc, ← mul_sum, ← sum_mul]
        exact mul_le_mul a1 (mul_le_mul (a2 0) p4 (prod_nonneg fun _ _ => n1 L) (by norm_num))
          (mul_nonneg (n1 0) (prod_nonneg fun _ _ => n1 L)) (by norm_num)
    _ = 64 * Δ := by
        rw [sum_const, Int.card_Ico, nsmul_eq_mul]; push_cast
        rw [show ((2 * (Δ : ℤ) - 0).toNat : ℝ) = 2 * Δ by
          rw [sub_zero]; have : (2 * (Δ : ℤ)).toNat = 2 * Δ := by omega
          rw [this]; push_cast; ring]
        ring

/-- Which slots carry the factor at `p`: the prime slots, and all slots for `p <= z`. -/
def onσ (z : ℕ) (σ : Fin 4 × Fin 2 → Bool) (p : ℕ) (j : Fin 18) : Bool :=
  lamForm σ j || decide (p ≤ z)

/-- The model weights at level `R`, with intervals. -/
noncomputable def Wm (z R : ℕ) (σ : Fin 4 × Fin 2 → Bool) (Y : ℝ) (j : Fin 18) (n : ℤ) : ℂ :=
  ((∏ p ∈ primesIn 2 R, gp p (onσ z σ p j) n : ℝ) : ℂ) * indI (jlo Y j) (jhi Y j) n

theorem psiZ_odd (x : Fin 7 → ℤ) (j : Fin 18) : Odd (psiZ Mf x j) := by
  have : Even (∑ l, Mf j l * x l) := by
    apply Finset.even_sum; intro l _
    apply Even.mul_right
    rw [Mf_eq_T]; fin_cases j <;> fin_cases l <;> decide
  unfold psiZ; exact this.sub_odd odd_one

theorem gp_two (n : ℤ) (hn : Odd n) : gp 2 true n = 2 := by
  unfold gp
  have : ¬ ((2 : ℕ) : ℤ) ∣ n := by
    push_cast; rw [← even_iff_two_dvd]; exact Int.not_even_iff_odd.mpr hn
  rw [if_pos rfl, if_neg this]
  norm_num

theorem primesIn_two (R : ℕ) (hR : 2 ≤ R) : primesIn 2 R = insert 2 (primesIn 3 R) := by
  ext p; simp only [primesIn, mem_filter, mem_Icc, mem_insert]; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases h : p = 2
    · left; exact h
    · right; exact ⟨⟨by have := h3.two_le; omega, h2⟩, h3⟩
  · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
    · subst h; exact ⟨⟨le_rfl, hR⟩, Nat.prime_two⟩
    · exact ⟨⟨by omega, h2⟩, h3⟩

theorem norm_gp_le (p : ℕ) (hp : 2 ≤ p) (on : Bool) (n : ℤ) :
    ‖(gp p on n : ℂ)‖ ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have h1 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    have : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have h0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    exact (one_le_inv₀ this).mpr (by linarith)
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold gp
  split_ifs
  · rw [abs_zero]; linarith
  · rw [abs_of_pos (by linarith)]
  · rw [abs_one]; exact h1

theorem onσ_filter (z : ℕ) (σ : Fin 4 × Fin 2 → Bool) (p : ℕ) :
    (univ.filter fun j => onσ z σ p j = true) = (if p ≤ z then univ else Sσ σ) := by
  ext j; unfold onσ Sσ; split_ifs with h <;> simp [h]

theorem Rg_support {Y : ℝ} {N : ℕ} {x : Fin 7 → ℤ} (hx : Rg Y x ≠ 0) (hN : 7.1 * Y + 1 ≤ N) :
    x ∈ boxZ 7 N := by
  have hp : ∀ j, indI (jlo Y j) (jhi Y j) (psiZ Mf x j) ≠ 0 := by
    intro j h0; apply hx; unfold Rg; rw [prod_eq_zero (mem_univ j) h0, mul_zero]
  have b : ∀ j, jlo Y j ≤ (psiZ Mf x j : ℝ) ∧ (psiZ Mf x j : ℝ) ≤ jhi Y j := fun j => indI_ne (hp j)
  have e : ∀ j : Fin 18, (psiZ Mf x j : ℝ) =
      ∑ l, ((MfT j l : ℤ) : ℝ) * x l - 1 := by
    intro j; simp only [psiZ, Mf_eq_T]; push_cast; rfl
  have b0 := b 0; have b1 := b 1; have b4 := b 4
  have b2 := b 2; have b6 := b 6; have b10 := b 10; have b14 := b 14
  rw [e] at b0 b1 b4 b2 b6 b10 b14
  simp [Fin.sum_univ_seven, MfT, jlo, jhi] at b0 b1 b4 b2 b6 b10 b14
  norm_num at b0 b1 b4 b2 b6 b10 b14
  simp only [boxZ, Fintype.mem_piFinset, mem_Icc]
  intro k
  have Y0 : 0 ≤ Y := by linarith [b0.1, b0.2]
  have key : |(x k : ℝ)| ≤ 7.1 * Y + 1 := by
    rw [abs_le]
    fin_cases k <;> simp <;> constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b4.1, b4.2, b2.1, b2.2,
      b6.1, b6.2, b10.1, b10.2, b14.1, b14.2]
  have := abs_le.mp (key.trans hN)
  constructor
  · have : (-(N : ℝ)) ≤ x k := this.1
    exact_mod_cast this
  · have : (x k : ℝ) ≤ N := this.2
    exact_mod_cast this

/-- The main term of the box sum with model weights. -/
theorem main_term (z R Δ c N : ℕ) (hz : 2 ≤ z) (hR : 2 ≤ R) (hΔ : Δ = 2 ^ c) (Y : ℝ)
    (hY : 0 ≤ Y) (σ : Fin 4 × Fin 2 → Bool)
    (hN : 8 * Y + ((2 * Δ * ∏ p ∈ primesIn 3 R, p : ℕ) : ℝ) + 1 ≤ N) :
    ‖Ssum Δ N (Wm z R σ Y) - (∑ x ∈ boxZ 7 N, Rg Y x) *
        ((2 : ℂ) ^ 18 * ((((2 * Δ : ℕ) : ℂ)) ^ 7)⁻¹ * (∑ t ∈ perBox (2 * Δ), cong Δ t) *
          ∏ p ∈ primesIn 3 R, (Ealm p (if p ≤ z then univ else Sσ σ) : ℂ))‖ ≤
      (2 ^ 18 * ∏ p ∈ primesIn 3 R, ((1 - 1 / (p : ℝ))⁻¹) ^ 18) *
        ((2 * N + 1) ^ 6 * (4 + 18 * (2 * (2 * (10 * (2 * Δ * ∏ p ∈ primesIn 3 R, p)) + 1)))) := by
  classical
  set s := primesIn 3 R
  set Q := 2 * Δ * ∏ p ∈ s, p
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hs3 : ∀ p ∈ s, 3 ≤ p := fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1
  have hΔ1 : 1 ≤ Δ := by rw [hΔ]; exact Nat.one_le_two_pow
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega)
    (prod_ne_zero_iff.mpr fun p hp => (hsP p hp).ne_zero))
  set F : (Fin 7 → ℤ) → ℂ := fun x => cong Δ x * ((2 : ℂ) ^ 18 * ∏ p ∈ s, Gloc p (onσ z σ p) x)
  -- (a) the box sum is the region sum of F
  have hsum : Ssum Δ N (Wm z R σ Y) = ∑ x ∈ boxZ 7 N, Rg Y x * F x := by
    unfold Ssum
    refine sum_congr rfl fun x _ => ?_
    simp only [Wm, Rg, F, Gloc, prod_mul_distrib]
    push_cast
    rw [prod_comm (s := univ) (t := primesIn 2 R), primesIn_two R hR,
      prod_insert (by simp [primesIn])]
    have two : ∏ j : Fin 18, (gp 2 (onσ z σ 2 j) (psiZ Mf x j) : ℂ) = 2 ^ 18 := by
      have : ∀ j : Fin 18, onσ z σ 2 j = true := fun j => by
        simp [onσ, show 2 ≤ z from hz]
      simp only [this, gp_two _ (psiZ_odd x _)]
      simp
    rw [two]
    ring
  -- (b) region sum of a periodic function
  have hcop : ∀ p ∈ s, Nat.Coprime (2 * Δ) p := by
    intro p hp
    rw [hΔ, ← pow_succ']
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two (hsP p hp)).mpr
      (by have := hs3 p hp; omega))
  have hper : Per Q F := by
    apply Per_mul (Per_of_dvd (dvd_mul_right _ _) (cong_per Δ))
    apply Per_mul (fun x => rfl)
    apply Per_prod
    intro p hp
    exact Per_of_dvd (Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) _) (Gloc_per p _)
  have hNQ : Q ≤ N := by
    have : (Q : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hRs : ∀ x, Rg Y x ≠ 0 → x ∈ boxZ 7 (N - Q) := by
    intro x hx
    apply Rg_support hx
    rw [Nat.cast_sub hNQ]
    linarith
  set BF : ℝ := 2 ^ 18 * ∏ p ∈ s, ((1 - 1 / (p : ℝ))⁻¹) ^ 18
  have hFB : ∀ x, ‖F x‖ ≤ BF := by
    intro x
    simp only [F, BF, norm_mul]
    have c1 := norm_cong_le Δ x
    have g1 : ‖∏ p ∈ s, Gloc p (onσ z σ p) x‖ ≤ ∏ p ∈ s, ((1 - 1 / (p : ℝ))⁻¹) ^ 18 := by
      rw [norm_prod]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
      unfold Gloc
      rw [norm_prod]
      calc ∏ j : Fin 18, ‖(gp p (onσ z σ p j) (psiZ Mf x j) : ℂ)‖
          ≤ ∏ _j : Fin 18, (1 - 1 / (p : ℝ))⁻¹ :=
            prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
              norm_gp_le p (by have := hs3 p hp; omega) _ _
        _ = _ := by simp
    have n2 : ‖(2 : ℂ) ^ 18‖ = 2 ^ 18 := by simp
    rw [n2]
    calc ‖cong Δ x‖ * (2 ^ 18 * ‖∏ p ∈ s, Gloc p (onσ z σ p) x‖)
        ≤ 1 * (2 ^ 18 * ∏ p ∈ s, ((1 - 1 / (p : ℝ))⁻¹) ^ 18) :=
          mul_le_mul c1 (mul_le_mul_of_nonneg_left g1 (by positivity)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have reg := region_sum N Q hQ1 hNQ (Rg Y) F hper hRs BF _ hFB
    (fun t ht => Rg_shift N Q Y t ht)
  -- (c) the period average
  have havg : avgQ Q F = (2 : ℂ) ^ 18 * ((((2 * Δ : ℕ) : ℂ)) ^ 7)⁻¹ *
      (∑ t ∈ perBox (2 * Δ), cong Δ t) * ∏ p ∈ s, (Ealm p (if p ≤ z then univ else Sσ σ) : ℂ) := by
    unfold avgQ
    simp only [F]
    have e1 : ∀ t, cong Δ t * ((2 : ℂ) ^ 18 * ∏ p ∈ s, Gloc p (onσ z σ p) t) =
        (2 : ℂ) ^ 18 * (cong Δ t * ∏ p ∈ s, Gloc p (onσ z σ p) t) := fun t => by ring
    simp only [e1, ← mul_sum]
    rw [crt_prod s hsP (2 * Δ) (by omega) hcop (cong Δ) (cong_per Δ) (fun p => Gloc p (onσ z σ p))
      (fun p _ => Gloc_per p _)]
    have loc : ∀ p ∈ s, ∑ v ∈ perBox p, Gloc p (onσ z σ p) v =
        ((p : ℂ) ^ 7) * (Ealm p (if p ≤ z then univ else Sσ σ) : ℂ) := by
      intro p hp
      rw [← onσ_filter, ← local_avg p (hsP p hp)]
      have : ((p : ℂ) ^ 7) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hsP p hp).ne_zero)
      rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
    rw [prod_congr rfl loc, prod_mul_distrib]
    have hQc : ((Q : ℕ) : ℂ) ^ 7 = (((2 * Δ : ℕ) : ℂ)) ^ 7 * ∏ p ∈ s, (p : ℂ) ^ 7 := by
      simp only [Q]; push_cast; rw [mul_pow, prod_pow]
    rw [hQc]
    have h2 : (((2 * Δ : ℕ) : ℂ)) ^ 7 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show 2 * Δ ≠ 0 by omega))
    have hp7 : ∏ p ∈ s, (p : ℂ) ^ 7 ≠ 0 :=
      prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (by exact_mod_cast (hsP p hp).ne_zero)
    field_simp
  rw [hsum, ← havg]
  have hQr : ((Q : ℕ) : ℝ) = 2 * (Δ : ℝ) * ((∏ p ∈ s, p : ℕ) : ℝ) := by
    simp only [Q]; push_cast; ring
  rw [hQr] at reg
  exact reg

end Review.Lemma1
