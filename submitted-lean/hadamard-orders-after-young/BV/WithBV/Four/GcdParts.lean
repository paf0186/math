/- Source: claude-review-four, Young/Review/GcdParts.lean. -/
import WithBV.Four.RepMain
import WithBV.Four.Blocks52
import WithBV.Four.Converge
import Young.WeightedMean

/-!
# Pieces of the first estimate of (holder)

four-density.tex Section 3, after (holder): relax `g = (L, L')` to any
`d` dividing `L, L', 2h`, split `G(LL'k)^2` by AM-GM, and bound the three
sums: over `L` by Young's Lemma 5.2 at modulus `d`, over `h` by counting,
and over `k` by the mean value of `G^J` in a residue class
(`Young.exists_sum_G_pow_modEq_le`, library).
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- Lemma 5.2 with the one prime `L - 1`, over `L = 0 mod d`. -/
theorem blockLG (h52 : YoungLemma52) (J : ℕ) : ∃ (A : ℝ) (κ : ℕ), 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ Yof X ^ (1/5:ℝ) →
      ∑ L ∈ (Ls8 (Yof X)).filter (fun L : ℕ => d ∣ L), lam (L-1) * Gz L ^ J ≤
        A * (Yof X / d) * Gz d ^ κ := by
  obtain ⟨A, κ, hA, ev⟩ := h52 41 3 (by norm_num) (by norm_num) J
  refine ⟨2 * A, κ, by positivity, ?_⟩
  filter_upwards [tendsto_Yof.eventually ev, tendsto_Yof.eventually (eventually_ge_atTop (exp 4))]
    with X ev big d d1 hY5
  set Y := Yof X
  have Y0 : 0 < Y := Yof_pos X
  have lY : 4 ≤ log Y := by simpa using log_le_log (exp_pos _) big
  have Y11 : (11:ℝ) ≤ Y := by
    have : (11:ℝ) ≤ exp 4 := by
      have := quadratic_le_exp_of_nonneg (x := (4:ℝ)) (by norm_num); linarith
    linarith
  set a : Fin 2 → ℤ := ![1, 1]
  set b : Fin 2 → ℤ := ![-1, 0]
  have ha : ∀ i, a i = 1 ∨ a i = 2 := by intro i; fin_cases i <;> simp [a]
  have hz : |((0:ℤ):ℝ)| ≤ 41 * Y := by norm_num; linarith
  have key := ev 1 a b (Or.inl rfl) ha (fun h => absurd h (by norm_num)) d 0 0 d1 hY5 hz
  have hK : Gz (Kof 1 a b) = 1 := by simp [Kof, a, Gz, Gf]
  rw [hK] at key
  set S := (Icc (-⌊41*Y⌋) ⌊41*Y⌋).filter (fun x : ℤ => x ≡ 0 [ZMOD (d:ℕ)] ∧ x ≠ 0 ∧
      ∀ i : Fin 2, (i : ℕ) < 1 → (a i * x + b i).natAbs.Prime ∧ 3 * Y ≤ a i * x + b i)
  have l8 : log (8*Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num) Y0.ne']
    have : log (8:ℝ) ≤ log Y := log_le_log (by norm_num) (by linarith)
    linarith
  have Gn : ∀ x : ℤ, 0 ≤ Gz x ^ J := fun x => pow_nonneg (le_trans zero_le_one (Gz_one_le x)) _
  have bound : ∀ L ∈ (Ls8 Y).filter (fun L : ℕ => d ∣ L),
      lam (L-1) * Gz L ^ J ≤ (2 * log Y) * (if (L:ℤ) ∈ S then Gz ((L:ℤ) - 0) ^ J else 0) := by
    intro L hL
    obtain ⟨hL8, hdL⟩ := mem_filter.mp hL
    have r := rng8 hL8
    by_cases hp : lam (L-1) ≠ 0
    · have p1 := prime_of_lam_ne hp
      have L1 : 1 ≤ L := by
        have : (1:ℝ) ≤ L := by linarith
        exact_mod_cast this
      have mem : (L:ℤ) ∈ S := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, by omega, fun i hi => ?_⟩
        · have : (0:ℤ) ≤ ⌊41*Y⌋ := Int.floor_nonneg.mpr (by positivity)
          omega
        · exact Int.le_floor.mpr (by push_cast; linarith)
        · exact (Int.modEq_zero_iff_dvd).mpr (by exact_mod_cast hdL)
        · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          subst hi0
          simp only [a, b, Matrix.cons_val_zero]
          refine ⟨?_, ?_⟩
          · have : (1 * (L:ℤ) + -1).natAbs = L-1 := by omega
            rw [this]; exact p1
          · push_cast; linarith
      rw [if_pos mem, sub_zero]
      refine mul_le_mul_of_nonneg_right ?_ (Gn _)
      refine (lam_le (by linarith) (M := 8*Y) ?_).trans l8
      have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
      linarith [r.2]
    · push_neg at hp
      rw [hp, zero_mul]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact Gn _
      · exact le_refl 0
  have inj : ∑ L ∈ (Ls8 Y).filter (fun L : ℕ => d ∣ L),
      (if (L:ℤ) ∈ S then Gz ((L:ℤ) - 0) ^ J else 0) ≤ ∑ x ∈ S, Gz (x - 0) ^ J := by
    rw [← sum_filter]
    rw [← sum_image (f := fun x : ℤ => Gz (x - 0) ^ J) (g := fun L : ℕ => (L:ℤ))
      (fun a _ b _ h => Nat.cast_injective h)]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => Gn _)
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hL).2
  have hd : (0:ℝ) < d := by exact_mod_cast d1
  calc _ ≤ ∑ L ∈ (Ls8 Y).filter (fun L : ℕ => d ∣ L),
        (2 * log Y) * (if (L:ℤ) ∈ S then Gz ((L:ℤ) - 0) ^ J else 0) := sum_le_sum bound
    _ = (2 * log Y) * ∑ L ∈ (Ls8 Y).filter (fun L : ℕ => d ∣ L),
        (if (L:ℤ) ∈ S then Gz ((L:ℤ) - 0) ^ J else 0) := (mul_sum ..).symm
    _ ≤ (2 * log Y) * (A * Y / (d * log Y ^ 1) * 1 * Gz d ^ κ) := by
        refine mul_le_mul_of_nonneg_left (inj.trans key) ?_ <;> positivity
    _ = 2 * A * (Y / d) * Gz d ^ κ := by field_simp

/-- The `h` with `d | 2h` in `|h| <= Y`. -/
theorem countH {Y : ℝ} (hY : 0 ≤ Y) {d : ℕ} (hd : 1 ≤ d) :
    (((Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2 * h)).card : ℝ) ≤ (4 * Y + 1) / d + 1 := by
  set M := ⌊Y⌋
  have M0 : 0 ≤ M := Int.floor_nonneg.mpr hY
  set s := (Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2 * h)
  have bd : ∀ h ∈ s, -M ≤ h ∧ h ≤ M := fun h hh => mem_Icc.mp (mem_filter.mp hh).1
  set T := s.image (fun h : ℤ => (2*h + 2*M + 1).toNat)
  have hT : T ⊆ Icc 1 (4*M+1).toNat := by
    intro n hn
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
    have := bd h hh
    rw [mem_Icc]; omega
  have hc : ∀ n ∈ T, ∀ n' ∈ T, n ≡ n' [MOD d] := by
    intro n hn n' hn'
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
    obtain ⟨h', hh', rfl⟩ := mem_image.mp hn'
    have d1 := (mem_filter.mp hh).2
    have d2 := (mem_filter.mp hh').2
    have b1 := bd h hh
    have b2 := bd h' hh'
    rw [Nat.modEq_iff_dvd]
    have e1 : (((2*h + 2*M + 1).toNat : ℕ) : ℤ) = 2*h + 2*M + 1 := Int.toNat_of_nonneg (by omega)
    have e2 : (((2*h' + 2*M + 1).toNat : ℕ) : ℤ) = 2*h' + 2*M + 1 := Int.toNat_of_nonneg (by omega)
    rw [e1, e2, show 2*h' + 2*M + 1 - (2*h + 2*M + 1) = 2*h' - 2*h by ring]
    exact dvd_sub d2 d1
  have inj : T.card = s.card := card_image_of_injOn (fun h hh h' hh' e => by
    have b1 := bd h hh
    have b2 := bd h' hh'
    omega)
  have := Young.card_le_of_modEq T hT hc
  rw [inj] at this
  have c4 : (((4*M+1).toNat : ℕ) : ℝ) ≤ 4 * Y + 1 := by
    have : (((4*M+1).toNat : ℕ) : ℝ) = ((4*M+1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this]; push_cast
    linarith [Int.floor_le Y]
  have dpos : (0:ℝ) < d := by exact_mod_cast hd
  calc (s.card : ℝ) ≤ (((4*M+1).toNat : ℕ) : ℝ) / d + 1 := this
    _ ≤ _ := by gcongr

/-- `sum_h G(k)^J` over `d | 2h`, `k = L - L' + 2h != 0`. -/
theorem sumK (J : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, ∀ {Y : ℝ}, 1 ≤ Y → ∀ {d : ℕ}, 1 ≤ d →
    (d:ℝ) ≤ √(3*Y) → ∀ {L L' : ℕ}, L ∈ Ls8 Y → L' ∈ Ls8 Y → d ∣ L → d ∣ L' →
      ∑ h ∈ (Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0),
        Gz ((L:ℤ) - L' + 2*h) ^ J ≤ C * (Y / d) * Gz d ^ A := by
  obtain ⟨C, C0, A, hC⟩ := Young.exists_sum_G_pow_modEq_le J
  refine ⟨12 * C, by positivity, A, ?_⟩
  intro Y hY d hd hd3 L L' hL hL' dL dL'
  set N := ⌊3*Y⌋₊
  set U := (Icc 1 N).filter (fun n => n ≡ 0 [MOD d])
  have dpos : (0:ℝ) < d := by exact_mod_cast hd
  have GdA : 1 ≤ Gz d ^ A := one_le_pow₀ (Gz_one_le _)
  have base : ∑ n ∈ U, Gf n ^ J ≤ 6 * C * (Y / d) * Gz d ^ A := by
    have h := hC d N 0 hd
    have Nr : (N:ℝ) ≤ 3*Y := Nat.floor_le (by linarith)
    have sq : √(N:ℝ) ≤ 3*Y / d := by
      rw [le_div_iff₀ dpos]
      calc √(N:ℝ) * d ≤ √(3*Y) * √(3*Y) :=
            mul_le_mul (sqrt_le_sqrt Nr) hd3 dpos.le (sqrt_nonneg _)
        _ = 3*Y := mul_self_sqrt (by linarith)
    have e : Gz d = Young.Sieve.G d := by unfold Gz Gf Young.Sieve.G; rw [Int.natAbs_natCast]
    calc ∑ n ∈ U, Gf n ^ J = ∑ n ∈ U, Young.Sieve.G n ^ J := rfl
      _ ≤ C * ((N:ℝ) / d * Young.Sieve.G d ^ A + √(N:ℝ)) := h
      _ ≤ C * (3*Y / d * Gz d ^ A + 3*Y / d * Gz d ^ A) := by
          rw [← e]
          gcongr
          calc √(N:ℝ) ≤ 3*Y/d := sq
            _ = 3*Y/d * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left GdA (by positivity)
      _ = _ := by ring
  have rL := rng8 hL
  have rL' := rng8 hL'
  set s := (Hs Y).filter (fun h : ℤ => (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0)
  have bd : ∀ h ∈ s, -⌊Y⌋ ≤ h ∧ h ≤ ⌊Y⌋ := fun h hh => mem_Icc.mp (mem_filter.mp hh).1
  have kdvd : ∀ h ∈ s, (d:ℤ) ∣ (L:ℤ) - L' + 2*h := fun h hh =>
    dvd_add (dvd_sub (by exact_mod_cast dL) (by exact_mod_cast dL')) (mem_filter.mp hh).2.1
  have kbd : ∀ h ∈ s, |(((L:ℤ) - L' + 2*h : ℤ) : ℝ)| ≤ 3*Y := by
    intro h hh
    have b := bd h hh
    have b1 : ((-⌊Y⌋ : ℤ) : ℝ) ≤ h := by exact_mod_cast b.1
    have b2 : (h : ℝ) ≤ ⌊Y⌋ := by exact_mod_cast b.2
    have fY := Int.floor_le Y
    push_cast at b1 ⊢
    rw [abs_le]; constructor <;> linarith
  have Gn : ∀ x : ℤ, 0 ≤ Gz x ^ J := fun x => pow_nonneg (le_trans zero_le_one (Gz_one_le x)) _
  -- one sign of `k` at a time
  have half : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∑ h ∈ s.filter (fun h => 0 < σ * ((L:ℤ) - L' + 2*h)), Gz ((L:ℤ) - L' + 2*h) ^ J ≤
        ∑ n ∈ U, Gf n ^ J := by
    intro σ hσ
    have inj : Set.InjOn (fun h : ℤ => (σ * ((L:ℤ) - L' + 2*h)).toNat)
        (s.filter (fun h => 0 < σ * ((L:ℤ) - L' + 2*h)) : Set ℤ) := by
      intro h hh h' hh' e
      have p1 := (mem_filter.mp hh).2
      have p2 := (mem_filter.mp hh').2
      simp only at e
      rcases hσ with rfl | rfl <;> omega
    calc ∑ h ∈ s.filter (fun h => 0 < σ * ((L:ℤ) - L' + 2*h)), Gz ((L:ℤ) - L' + 2*h) ^ J
        = ∑ h ∈ s.filter (fun h => 0 < σ * ((L:ℤ) - L' + 2*h)),
            Gf ((σ * ((L:ℤ) - L' + 2*h)).toNat) ^ J := by
          refine sum_congr rfl fun h hh => ?_
          have hp := (mem_filter.mp hh).2
          congr 1
          unfold Gz
          congr 1
          rcases hσ with rfl | rfl <;> omega
      _ = ∑ n ∈ (s.filter (fun h => 0 < σ * ((L:ℤ) - L' + 2*h))).image
            (fun h : ℤ => (σ * ((L:ℤ) - L' + 2*h)).toNat), Gf n ^ J := (sum_image (f := fun n : ℕ => Gf n ^ J) inj).symm
      _ ≤ ∑ n ∈ U, Gf n ^ J := by
          refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
            (fun n _ _ => pow_nonneg (Gf_nonneg _) _)
          obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
          obtain ⟨hs, hp⟩ := mem_filter.mp hh
          have kb := kbd h hs
          have kd := kdvd h hs
          have e : (((σ * ((L:ℤ) - L' + 2*h)).toNat : ℕ) : ℤ) = σ * ((L:ℤ) - L' + 2*h) :=
            Int.toNat_of_nonneg hp.le
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, ?_⟩
          · have : (((σ * ((L:ℤ) - L' + 2*h)).toNat : ℕ) : ℝ) =
                ((σ * ((L:ℤ) - L' + 2*h) : ℤ) : ℝ) := by
              rw [← e]; rfl
            rw [this]
            rw [abs_le] at kb
            rcases hσ with rfl | rfl <;> push_cast at kb ⊢ <;> linarith [kb.1, kb.2]
          · apply (Nat.modEq_zero_iff_dvd).mpr
            have : (d:ℤ) ∣ (((σ * ((L:ℤ) - L' + 2*h)).toNat : ℕ) : ℤ) := by
              rw [e]; exact dvd_mul_of_dvd_right kd _
            exact_mod_cast this
  have split := sum_filter_add_sum_filter_not s (fun h => 0 < (1:ℤ) * ((L:ℤ) - L' + 2*h))
    (fun h => Gz ((L:ℤ) - L' + 2*h) ^ J)
  have neg : ∑ h ∈ s.filter (fun h => ¬ 0 < (1:ℤ) * ((L:ℤ) - L' + 2*h)), Gz ((L:ℤ) - L' + 2*h) ^ J =
      ∑ h ∈ s.filter (fun h => 0 < (-1:ℤ) * ((L:ℤ) - L' + 2*h)), Gz ((L:ℤ) - L' + 2*h) ^ J := by
    refine sum_congr ?_ fun _ _ => rfl
    ext h
    simp only [mem_filter]
    constructor
    · rintro ⟨hs, hn⟩; exact ⟨hs, by have := (mem_filter.mp hs).2.2; omega⟩
    · rintro ⟨hs, hn⟩; exact ⟨hs, by omega⟩
  rw [← split, neg]
  have h1 := half 1 (Or.inl rfl)
  have h2 := half (-1) (Or.inr rfl)
  linarith

theorem amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a^3 + b^3 + c^3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b-c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a-c))]

/-- Relax `g = (L, L')` to every `d` dividing `L, L', 2h`, and split `G` by AM-GM. -/
theorem wA_relax {Y : ℝ} {L L' : ℕ} (hL : L ∈ Ls8 Y) (h : ℤ) :
    wA L L' h ^ (4/3:ℝ) ≤ ∑ d ∈ Icc 1 ⌊8*Y⌋₊,
      (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0 then
        (d:ℝ) ^ (4/3:ℝ) * ((Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3) else 0) := by
  have Gn := fun x : ℤ => le_trans zero_le_one (Gz_one_le x)
  have tn : ∀ d ∈ Icc 1 ⌊8*Y⌋₊, 0 ≤ (if d ∣ L ∧ d ∣ L' ∧ (d:ℤ) ∣ 2*h ∧ (L:ℤ) - L' + 2*h ≠ 0 then
        (d:ℝ) ^ (4/3:ℝ) * ((Gz L ^ 6 + Gz L' ^ 6 + Gz ((L:ℤ) - L' + 2*h) ^ 6) / 3) else 0) := by
    intro d _; split_ifs
    · have := Gn L; have := Gn L'; have := Gn ((L:ℤ) - L' + 2*h); positivity
    · exact le_refl 0
  unfold wA
  split_ifs with hc
  · set g := Nat.gcd L L'
    have L0 : 0 < L := by have := (mem_filter.mp hL).2; omega
    have g1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ L0
    have gL : g ≤ ⌊8*Y⌋₊ := by
      refine (Nat.gcd_le_left _ L0).trans (Nat.le_floor ?_)
      linarith [(rng8 hL).2, (rng8 hL).1]
    have mem : g ∈ Icc 1 ⌊8*Y⌋₊ := mem_Icc.mpr ⟨g1, gL⟩
    refine le_trans ?_ (single_le_sum tn mem)
    rw [if_pos ⟨Nat.gcd_dvd_left L L', Nat.gcd_dvd_right L L', hc.2, hc.1⟩]
    set k := (L:ℤ) - L' + 2*h
    have e : Gf ((L:ℤ) * L' * k).natAbs = Gz ((L:ℤ) * L' * k) := rfl
    rw [e, mul_rpow (by positivity) (Gn _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have G1 := Gz_one_le ((L:ℤ) * L' * k)
    calc Gz ((L:ℤ) * L' * k) ^ (4/3:ℝ) ≤ Gz ((L:ℤ) * L' * k) ^ (2:ℝ) :=
          rpow_le_rpow_of_exponent_le G1 (by norm_num)
      _ = Gz ((L:ℤ) * L' * k) ^ 2 := by norm_cast
      _ ≤ (Gz L * Gz L' * Gz k) ^ 2 := by
          refine pow_le_pow_left₀ (Gn _) ?_ 2
          calc Gz ((L:ℤ) * L' * k) ≤ Gz ((L:ℤ) * L') * Gz k := Gz_mul_le _ _
            _ ≤ (Gz L * Gz L') * Gz k :=
                mul_le_mul_of_nonneg_right (Gz_mul_le _ _) (Gn _)
      _ = Gz L ^ 2 * Gz L' ^ 2 * Gz k ^ 2 := by ring
      _ ≤ ((Gz L ^ 2) ^ 3 + (Gz L' ^ 2) ^ 3 + (Gz k ^ 2) ^ 3) / 3 :=
          amgm3 (by positivity) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [zero_rpow (by norm_num)]
    exact sum_nonneg tn

end Young.Review
