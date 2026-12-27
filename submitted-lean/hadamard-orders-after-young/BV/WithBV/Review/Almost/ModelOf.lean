/- Source: claude-young-review, Review/Almost/ModelOf.lean. -/
import WithBV.Review.Almost.ModelPoint
import WithBV.Review.Almost.ModelAsymp

/-!
# (model) from (short), Siegel-Walfisz and the PNT (almost.tex Section 5)

Fix `eta`. Markov removes the `n` with a large sum `sum_{p | (n-1)(2n+1)} 1/p`;
for the rest the local product is at least `kappa`. If some `t in [n, n+1)`
has small kernel errors, `F_{B_z}(n) >= eps M` with `eps = 0.00007 kappa`.
The `n` with no such `t` are few: (short) with `A = 2`, summed over the
classes of `n` modulo `d`, the 50 kernels and the classes `r' < W`, bounds
the integral of the errors' squares, and `Delta^5 <= log X`.
-/

open Finset Real MeasureTheory Filter

namespace Review.Almost

theorem aN_mod (X z n r' L : ℕ) : aN X z (n % dz X z) r' L = aN X z n r' L := by
  unfold aN
  have h2 : (L + n % dz X z) % (2 * Δ X) = (L + n) % (2 * Δ X) := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (⟨Ws z, rfl⟩ : 2 * Δ X ∣ dz X z), ← Nat.add_mod]
  have hp : ∀ p ∈ primesIn 3 z, ∀ a b, goodN (n % dz X z) p a b ↔ goodN n p a b := by
    intro p hp a b
    have pd : p ∣ dz X z := Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) _
    have : ((n % dz X z : ℕ) : ZMod p) = (n : ZMod p) := by
      rw [← ZMod.natCast_mod (n % dz X z) p, Nat.mod_mod_of_dvd _ pd, ZMod.natCast_mod]
    unfold goodN; rw [this]
  have hc : (7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X ∧ (L + n % dz X z) % (2 * Δ X) = 0 ∧
      ∀ p ∈ primesIn 3 z, goodN (n % dz X z) p (L % p) (r' % p)) ↔
      (7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X ∧ (L + n) % (2 * Δ X) = 0 ∧
      ∀ p ∈ primesIn 3 z, goodN n p (L % p) (r' % p)) := by
    rw [h2]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (forall₂_congr fun p hp' => hp p hp' _ _)))
  by_cases h : 7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X ∧ (L + n) % (2 * Δ X) = 0 ∧
      ∀ p ∈ primesIn 3 z, goodN n p (L % p) (r' % p)
  · rw [if_pos (hc.mpr h), if_pos h]
  · rw [if_neg (mt hc.mp h), if_neg h]

theorem aN_zero_of_not_cop {X z n r' : ℕ} (h : ¬ Nat.Coprime r' (Ws z)) (L : ℕ) :
    aN X z n r' L = 0 := by
  obtain ⟨p, pp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hp : p ∈ primesIn 3 z := by
    obtain ⟨q, hq, hpq⟩ := (pp.prime.dvd_finsetProd_iff _).mp h2
    rwa [(Nat.prime_dvd_prime_iff_eq pp (primesIn_prime hq)).mp hpq]
  unfold aN
  rw [if_neg]
  · ring
  · rintro ⟨_, _, _, g⟩
    apply (g p hp).1
    rw [ZMod.natCast_mod]
    exact (ZMod.natCast_eq_zero_iff r' p).mpr h1

theorem aN_supp {X z n r' L : ℕ} (h : aN X z n r' L ≠ 0) :
    7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X := by
  unfold aN at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2.1⟩
  · simp at h

theorem rc_coprime {X z r' : ℕ} (hΔ : 2 ≤ Δ X) (h : Nat.Coprime r' (Ws z)) :
    Nat.Coprime (rc X z r') (dz X z) := by
  obtain ⟨m1, m2⟩ := rc_mod X z r'
  unfold dz
  apply Nat.Coprime.mul_right
  · obtain ⟨c, hc⟩ : ∃ c, Δ X = 2 ^ c := ⟨_, rfl⟩
    have odd : rc X z r' % 2 = 1 := by
      have d2 : 2 ∣ 2 * Δ X := dvd_mul_right 2 _
      rw [← Nat.mod_mod_of_dvd _ d2, m1, Nat.mod_eq_of_lt (show 2 * Δ X - 3 < 2 * Δ X by omega)]
      omega
    rw [hc, ← pow_succ']
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right _
  · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, m2, ← Nat.gcd_rec, Nat.gcd_comm]
    exact h

theorem aN_le_log {X z n r' L : ℕ} (hl : cz z ^ 2 + 14 ≤ log X) :
    aN X z n r' L ≤ log X ^ 2 := by
  have cz0 := sq_nonneg (cz z)
  have l14 : 14 ≤ log (X : ℝ) := by linarith
  unfold aN
  split_ifs with h
  · obtain ⟨h1, h2, _, _⟩ := h
    have Y1 : 1 ≤ Y X := by
      unfold Y; exact one_le_exp (rpow_nonneg (by linarith) _)
    have lam_le : lam (2 * L - 1) ≤ log (15 * Y X) := by
      unfold lam; split_ifs with hp
      · have p1 : (1 : ℝ) ≤ ((2 * L - 1 : ℕ) : ℝ) := by exact_mod_cast hp.one_lt.le
        apply log_le_log (by linarith)
        have : ((2 * L - 1 : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 * L) 1
        push_cast at this
        linarith
      · exact log_nonneg (by linarith)
    have logY : log (15 * Y X) ≤ 14 + log X := by
      rw [log_mul (by norm_num) (Y_pos X).ne', Y, log_exp]
      have a : log 15 ≤ 14 := by
        have := log_le_sub_one_of_pos (show (0 : ℝ) < 15 by norm_num); linarith
      have b : log (X : ℝ) ^ (9 / 10 : ℝ) ≤ log X := by
        calc log (X : ℝ) ^ (9 / 10 : ℝ) ≤ log (X : ℝ) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = log X := rpow_one _
      linarith
    calc cz z ^ 2 * lam (2 * L - 1) * 1 ≤ cz z ^ 2 * (14 + log X) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (lam_le.trans logY) cz0
      _ ≤ (log X - 14) * (14 + log X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ log X ^ 2 := by nlinarith
  · rw [mul_zero]; positivity

theorem Skern_zero (b φ : ℝ → ℝ) (X d r : ℕ) (t : ℝ) : Skern b φ X d r (fun _ => 0) t = 0 := by
  simp [Skern]

theorem Mkern_zero (φ : ℝ → ℝ) (X d : ℕ) (t : ℝ) : Mkern φ X d (fun _ => 0) t = 0 := by
  simp [Mkern]

set_option maxHeartbeats 4000000 in
/-- (model) of almost.tex from (short), Siegel-Walfisz and the PNT for `theta`. -/
theorem model_of (sh : Short) (sw : Review.Published.SiegelWalfiszAP)
    (pnt : Review.Published.ThetaPNT) : Model := by
  classical
  intro η hη
  set K : ℝ := 18 / η with hK
  set κ : ℝ := 9 / 32 * exp (-(9 * K)) with hκ
  set ε : ℝ := 0.00007 * κ with hε
  have κ0 : 0 < κ := by positivity
  have ε0 : 0 < ε := by positivity
  have K0 : 0 < K := by positivity
  refine ⟨ε, ε0, ?_⟩
  obtain ⟨Y0, hY0⟩ := harmonic_class sw pnt
  have sk := fun m : ℕ => sh 7 7.1 (by norm_num) (by norm_num) (by norm_num) bBump bBump_props.1
    bBump_props.2.1 bBump_props.2.2.1 bBump_props.2.2.2.1 (kBump m) (kBump_props m).1
    (kBump_props m).2.1 2 (by norm_num)
  choose C hC hCev using sk
  set Cm := ∑ m ∈ range 50, C m
  have Cle : ∀ m ∈ range 50, C m ≤ Cm := fun m hm =>
    single_le_sum (f := C) (fun i _ => (hC i).le) hm
  have Cm0 : 0 ≤ Cm := sum_nonneg fun m _ => (hC m).le
  filter_upwards [eventually_ge_atTop 3] with z hz
  set W := Ws z
  have Wpos : 0 < W := Ws_pos z
  have W1 : (1 : ℝ) ≤ W := by exact_mod_cast Wpos
  filter_upwards [eventually_ge_atTop (max z 1), ev_Y_ge (max 1000 Y0),
    ev_cY_sq 100000 (by norm_num), ev_loglog_ge 2, ev_poly (32 + 8 * W) (by positivity),
    ev_logX_ge (cz z ^ 2 + 14 + 600 * (W : ℝ) ^ 3 * Cm / (ε ^ 2 * η)),
    (eventually_all_finset (range 50)).mpr fun m _ => hCev m] with X hX1 hYb hXY hu hpoly hl hsh
  have Xz : z ≤ X := le_trans (le_max_left _ _) hX1
  have X1 : 1 ≤ X := le_trans (le_max_right _ _) hX1
  have hXp : (0 : ℝ) < X := by exact_mod_cast X1
  have hY : 1000 ≤ Y X := le_trans (le_max_left _ _) hYb
  have hYY0 : Y0 ≤ Y X := le_trans (le_max_right _ _) hYb
  have cz0 := sq_nonneg (cz z)
  have frac0 : 0 ≤ 600 * (W : ℝ) ^ 3 * Cm / (ε ^ 2 * η) := by positivity
  have l14 : 14 ≤ log (X : ℝ) := by linarith
  have hlc : cz z ^ 2 + 14 ≤ log (X : ℝ) := by linarith
  have hlW : 600 * (W : ℝ) ^ 3 * Cm / (ε ^ 2 * η) ≤ log (X : ℝ) := by linarith
  have hΔ2 : 2 ≤ Δ X := by
    have : (2 : ℝ) ≤ Δ X := hu.trans (le_Δ X)
    exact_mod_cast this
  have Δup : (Δ X : ℝ) ≤ 2 * (log (log (X : ℝ)) + 1) := Δ_le X (by linarith)
  have Δ0 : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  set u := log (log (X : ℝ))
  have u1 : 1 ≤ u + 1 := by linarith
  have pw : u + 1 ≤ (u + 1) ^ 5 := le_self_pow₀ u1 (by norm_num)
  have rp1 : log (X : ℝ) ^ (1 / 2 : ℝ) ≤ log (X : ℝ) ^ (9 / 10 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have rp2 : log (X : ℝ) ^ (9 / 10 : ℝ) ≤ log (X : ℝ) := by
    calc log (X : ℝ) ^ (9 / 10 : ℝ) ≤ log (X : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = log X := rpow_one _
  have u5 : 0 ≤ (u + 1) ^ 5 := by positivity
  have Δ5 : (Δ X : ℝ) ^ 5 ≤ log X := by
    calc (Δ X : ℝ) ^ 5 ≤ (2 * (u + 1)) ^ 5 := pow_le_pow_left₀ Δ0.le Δup 5
      _ = 32 * (u + 1) ^ 5 := by ring
      _ ≤ (32 + 8 * W) * (u + 1) ^ 5 := by nlinarith
      _ ≤ _ := hpoly.trans (rp1.trans rp2)
  have dzR : (dz X z : ℝ) = 2 * Δ X * W := by unfold dz; push_cast; ring
  have dzpos : 0 < dz X z := by unfold dz; positivity
  have dz_small : 2 * (dz X z : ℝ) ≤ log (X : ℝ) ^ (9 / 10 : ℝ) := by
    rw [dzR]
    calc 2 * (2 * (Δ X : ℝ) * W) ≤ 2 * (2 * (2 * (u + 1)) * W) := by gcongr
      _ = 8 * W * (u + 1) := by ring
      _ ≤ (32 + 8 * W) * (u + 1) ^ 5 := by nlinarith
      _ ≤ _ := hpoly.trans rp1
  have hlog14 : log (X : ℝ) ^ (9 / 10 : ℝ) ≤ log (14 * Y X) := by
    rw [log_mul (by norm_num) (Y_pos X).ne', Y, log_exp]
    have : 0 < log (14 : ℝ) := log_pos (by norm_num)
    linarith
  have dz_log : (dz X z : ℝ) ≤ log (X : ℝ) ^ 2 := by
    have d0 : (0 : ℝ) ≤ dz X z := Nat.cast_nonneg _
    have h1 : (dz X z : ℝ) ≤ log X := by linarith
    have h2 : log (X : ℝ) ≤ log (X : ℝ) ^ 2 := by nlinarith
    linarith
  have harm : ∀ L1 : ℕ, 1 ≤ L1 → Nat.Coprime (2 * L1 - 1) (2 * dz X z) →
      0.007 / (dz X z).totient ≤
        ∑ L ∈ (Lwin (Y X)).filter (fun L => L % dz X z = L1 % dz X z), lam (2 * L - 1) / L :=
    fun L1 h1 hc => hY0 (Y X) hYY0 (dz X z) L1 dzpos h1 (by push_cast; linarith) hc
  have hQ : 11 ≤ Q X := by
    unfold Q; rw [le_div_iff₀ (Y_pos X)]; nlinarith
  -- the kernel for each n
  have hm : ∀ n : ℕ, ∃ m : ℕ, X ≤ n → n ≤ 2 * X → m < 50 ∧
      |(n : ℝ) / X * (5.1 / (1 + (m + 1 / 2) / 50)) - 5.1| ≤ 0.051 := by
    intro n
    by_cases h : X ≤ n ∧ n ≤ 2 * X
    · have a : (X : ℝ) ≤ n := by exact_mod_cast h.1
      have b : (n : ℝ) ≤ 2 * X := by exact_mod_cast h.2
      obtain ⟨m, hm1, hm2⟩ := kernel_center ((n : ℝ) / X) (by rw [le_div_iff₀ hXp]; linarith)
        (by rw [div_le_iff₀ hXp]; linarith)
      exact ⟨m, fun _ _ => ⟨hm1, hm2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose mf hmf using hm
  set E : ℕ → ℕ → ℕ → ℝ → ℝ := fun c m r' t =>
    Skern bBump (kBump m) X (dz X z) (rc X z r') (aN X z c r') t -
      Mkern (kBump m) X (dz X z) (aN X z c r') t with hE
  set fH : ℝ → ℝ := fun t => ∑ c ∈ range (dz X z), ∑ m ∈ range 50, ∑ r' ∈ range W,
    E c m r' t ^ 2 / t with hfH
  set S1 := (Icc X (2 * X)).filter fun n =>
    K < ∑ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)), 1 / (p : ℝ)
  set Bad := (Icc X (2 * X)).filter fun n : ℕ => Odd n ∧ ∀ t ∈ Set.Ico (n : ℝ) (n + 1),
    ε ^ 2 * M X ^ 2 / W < ∑ r' ∈ range W, E (n % dz X z) (mf n) r' t ^ 2
  -- small model counts are Markov-bad or have no good t
  have sub : (Icc X (2 * X)).filter (fun n => Odd n ∧ F (Bz z) X n < ε * M X) ⊆ S1 ∪ Bad := by
    intro n hn
    obtain ⟨hI, hodd, hF⟩ := mem_filter.mp hn
    by_cases hk : K < ∑ p ∈ (primesIn 5 z).filter (fun p => p ∣ (n - 1) * (2 * n + 1)), 1 / (p : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hI, hk⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hI, hodd, fun t ht => ?_⟩)
      by_contra hle
      push_neg at hle
      obtain ⟨n1, n2⟩ := mem_Icc.mp hI
      obtain ⟨m50, hc⟩ := hmf n n1 n2
      have M0 := M_pos X
      have cs := sum_abs_le_of_sq (s := range W) (fun r' => E (n % dz X z) (mf n) r' t)
        (ε * M X) (by positivity) (by simp [Wpos]) (by rw [card_range, mul_pow]; exact hle)
      have eqs : ∑ r' ∈ range W, |(fun r' => E (n % dz X z) (mf n) r' t) r'| =
          ∑ r' ∈ range W, |Skern bBump (kBump (mf n)) X (dz X z) (rc X z r') (aN X z n r') t -
            Mkern (kBump (mf n)) X (dz X z) (aN X z n r') t| := by
        refine sum_congr rfl fun r' _ => ?_
        have : aN X z (n % dz X z) r' = aN X z n r' := funext (aN_mod X z n r')
        simp only [hE, this]
      rw [eqs] at cs
      have FL := F_lower (m := mf n) (t := t) (ι := 0.005) (by omega) hY hXY hΔ2 hodd n1 n2
        ht.1 ht.2 hc harm (by norm_num) (kernel_integral (mf n) (Q X) hQ)
      have pl := prod_lower z n hz (by omega)
      have hk' := not_lt.mp hk
      have Pk : κ ≤ ∏ p ∈ primesIn 3 z, fK n p := by
        refine le_trans ?_ pl
        rw [hκ]
        gcongr
      have : 0.028 * 0.005 * M X * κ ≤ 0.028 * 0.005 * M X * ∏ p ∈ primesIn 3 z, fK n p := by
        gcongr
      have e2 : 0.028 * 0.005 * M X * κ = 2 * (ε * M X) := by rw [hε]; ring
      linarith
  -- Markov
  have c1 : (S1.card : ℝ) ≤ η * X / 3 := by
    have := markov z X K K0 Xz X1
    calc (S1.card : ℝ) ≤ 6 * X / K := this
      _ = η * X / 3 := by rw [hK]; field_simp; ring
  -- the integral bound
  have Eint : ∀ c m r', IntegrableOn (fun t => E c m r' t ^ 2 / t)
      (Set.Icc (X : ℝ) (2 * X)) := fun c m r' =>
    err_integrable (kBump m) (kBump_props m).1.continuous
      (fun s => abs_le.mpr ⟨by linarith [(kBump_props m).2.2.1 s], (kBump_props m).2.2.2.1 s⟩)
      X (dz X z) (rc X z r') (aN X z c r') hXp
  have int1 : ∀ c m, IntegrableOn (fun t => ∑ r' ∈ range W, E c m r' t ^ 2 / t)
      (Set.Icc (X : ℝ) (2 * X)) := fun c m =>
    integrable_finsetSum _ fun r' _ => Eint c m r'
  have int2 : ∀ c, IntegrableOn (fun t => ∑ m ∈ range 50, ∑ r' ∈ range W, E c m r' t ^ 2 / t)
      (Set.Icc (X : ℝ) (2 * X)) := fun c =>
    integrable_finsetSum _ fun m _ => int1 c m
  have fint : IntegrableOn fH (Set.Icc (X : ℝ) (2 * X)) :=
    integrable_finsetSum _ fun c _ => int2 c
  set B0 := Cm * Y X ^ 2 * log (X : ℝ) ^ (-(2 : ℝ))
  have each : ∀ c, ∀ m ∈ range 50, ∀ r',
      ∫ t in Set.Icc (X : ℝ) (2 * X), E c m r' t ^ 2 / t ≤ B0 := by
    intro c m hm r'
    have lp : 0 ≤ log (X : ℝ) ^ (-(2 : ℝ)) := rpow_nonneg (by linarith) _
    by_cases hcop : Nat.Coprime r' W
    · have := hsh m hm (dz X z) dzpos dz_log (rc X z r') (rc_coprime hΔ2 hcop) (aN X z c r')
        (aN_nonneg X z c r') (fun L => aN_le_log hlc) (fun L h => aN_supp h)
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Cle m hm) (sq_nonneg _)) lp
    · have z0 : aN X z c r' = fun _ => 0 := funext (aN_zero_of_not_cop hcop)
      have : (fun t => E c m r' t ^ 2 / t) = fun _ => 0 := by
        funext t; simp only [hE, z0, Skern_zero, Mkern_zero]; ring
      rw [this, integral_zero]
      positivity
  have intb : ∫ t in Set.Icc (X : ℝ) (2 * X), fH t ≤ (dz X z : ℝ) * 50 * W * B0 := by
    rw [hfH, integral_finsetSum _ fun c _ => int2 c]
    calc ∑ c ∈ range (dz X z), ∫ t in Set.Icc (X : ℝ) (2 * X),
          ∑ m ∈ range 50, ∑ r' ∈ range W, E c m r' t ^ 2 / t
        ≤ ∑ c ∈ range (dz X z), ((50 : ℝ) * (W * B0)) := by
          refine sum_le_sum fun c _ => ?_
          rw [integral_finsetSum _ fun m _ => int1 c m]
          calc ∑ m ∈ range 50, ∫ t in Set.Icc (X : ℝ) (2 * X),
                ∑ r' ∈ range W, E c m r' t ^ 2 / t ≤ ∑ m ∈ range 50, (W * B0 : ℝ) := by
                refine sum_le_sum fun m hm => ?_
                rw [integral_finsetSum _ fun r' _ => Eint c m r']
                calc ∑ r' ∈ range W, ∫ t in Set.Icc (X : ℝ) (2 * X), E c m r' t ^ 2 / t
                    ≤ ∑ r' ∈ range W, B0 := sum_le_sum fun r' _ => each c m hm r'
                  _ = W * B0 := by rw [sum_const, card_range, nsmul_eq_mul]
            _ = 50 * (W * B0) := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num
      _ = (dz X z : ℝ) * 50 * W * B0 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- counting the bad n
  set c0 : ℝ := ε ^ 2 * M X ^ 2 / W / (2 * X)
  have M0 := M_pos X
  have c0p : 0 < c0 := by positivity
  have cnt := count_le_integral X fH fint
    (fun t ht => by
      have tp : 0 < t := lt_of_lt_of_le hXp ht.1
      simp only [hfH]
      exact sum_nonneg fun c _ => sum_nonneg fun m _ => sum_nonneg fun r' _ => by positivity)
    Bad
    (fun n hn => by
      obtain ⟨hI, hodd, _⟩ := mem_filter.mp hn
      obtain ⟨n1, n2⟩ := mem_Icc.mp hI
      have := Nat.odd_iff.mp hodd
      exact ⟨n1, by omega⟩)
    c0
    (fun n hn t ht => by
      obtain ⟨hI, hodd, hbad⟩ := mem_filter.mp hn
      obtain ⟨n1, n2⟩ := mem_Icc.mp hI
      obtain ⟨m50, _⟩ := hmf n n1 n2
      have hb := hbad t ht
      have n1' : (X : ℝ) ≤ n := by exact_mod_cast n1
      have n2' : (n : ℝ) + 1 ≤ 2 * X := by
        have := Nat.odd_iff.mp hodd
        have : n + 1 ≤ 2 * X := by omega
        exact_mod_cast this
      have tp : 0 < t := by linarith [ht.1]
      have t2 : t ≤ 2 * X := by linarith [ht.2]
      have nn : ∀ c m, 0 ≤ ∑ r' ∈ range W, E c m r' t ^ 2 / t := fun c m =>
        sum_nonneg fun r' _ => by positivity
      have inner : ∑ r' ∈ range W, E (n % dz X z) (mf n) r' t ^ 2 / t ≤ fH t := by
        simp only [hfH]
        refine le_trans ?_ (single_le_sum (f := fun c => ∑ m ∈ range 50, ∑ r' ∈ range W,
          E c m r' t ^ 2 / t) (fun c _ => sum_nonneg fun m _ => nn c m)
          (mem_range.mpr (Nat.mod_lt n dzpos)))
        exact single_le_sum (f := fun m => ∑ r' ∈ range W, E (n % dz X z) m r' t ^ 2 / t)
          (fun m _ => nn _ m) (mem_range.mpr m50)
      rw [← sum_div] at inner
      have q0 : 0 < ε ^ 2 * M X ^ 2 / W := by positivity
      calc c0 = ε ^ 2 * M X ^ 2 / W / (2 * X) := rfl
        _ ≤ ε ^ 2 * M X ^ 2 / W / t := div_le_div_of_nonneg_left q0.le tp t2
        _ ≤ (∑ r' ∈ range W, E (n % dz X z) (mf n) r' t ^ 2) / t :=
          div_le_div_of_nonneg_right hb.le tp.le
        _ ≤ fH t := inner)
  have key : (dz X z : ℝ) * 50 * W * B0 ≤ c0 * (η * X / 3) := by
    have l0 : 0 < log (X : ℝ) := by linarith
    have rp : log (X : ℝ) ^ (-(2 : ℝ)) = 1 / log (X : ℝ) ^ 2 := by
      rw [rpow_neg l0.le, rpow_two, one_div]
    set D := Y X ^ 2 / (6 * W * (Δ X : ℝ) ^ 4 * log (X : ℝ) ^ 2)
    have D0 : 0 ≤ D := by positivity
    have lhs : (dz X z : ℝ) * 50 * W * B0 = (600 * (Δ X : ℝ) ^ 5 * W ^ 3 * Cm) * D := by
      simp only [B0, D]; rw [dzR, rp]; field_simp; ring
    have rhs : c0 * (η * X / 3) = (ε ^ 2 * η * log (X : ℝ) ^ 2) * D := by
      simp only [c0, D]; unfold M; field_simp; ring
    rw [lhs, rhs]
    apply mul_le_mul_of_nonneg_right _ D0
    have a : 600 * (W : ℝ) ^ 3 * Cm ≤ ε ^ 2 * η * log X := by
      have := hlW; rw [div_le_iff₀ (by positivity)] at this; linarith
    have b : 0 ≤ 600 * (W : ℝ) ^ 3 * Cm := by positivity
    calc 600 * (Δ X : ℝ) ^ 5 * W ^ 3 * Cm = (600 * (W : ℝ) ^ 3 * Cm) * (Δ X : ℝ) ^ 5 := by ring
      _ ≤ (600 * (W : ℝ) ^ 3 * Cm) * log X := mul_le_mul_of_nonneg_left Δ5 b
      _ ≤ (ε ^ 2 * η * log X) * log X := mul_le_mul_of_nonneg_right a l0.le
      _ = ε ^ 2 * η * log (X : ℝ) ^ 2 := by ring
  have c2 : (Bad.card : ℝ) ≤ η * X / 3 := by
    exact le_of_mul_le_mul_left (cnt.trans (intb.trans key)) c0p
  calc (((Icc X (2 * X)).filter fun n => Odd n ∧ F (Bz z) X n < ε * M X).card : ℝ)
      ≤ ((S1 ∪ Bad).card : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ (S1.card : ℝ) + Bad.card := by exact_mod_cast card_union_le S1 Bad
    _ ≤ η * X / 3 + η * X / 3 := add_le_add c1 c2
    _ ≤ η * X := by nlinarith

end Review.Almost
