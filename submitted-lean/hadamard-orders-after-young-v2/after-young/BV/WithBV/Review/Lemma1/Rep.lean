/- Source: claude-young-review, Review/Lemma1/Rep.lean. -/
import WithBV.Review.Lemma1.Setup

/-!
# The 18-form sums `T_sigma` as box sums

`Ssum Δ N1 W = sum_{x in [-N1, N1]^7} cong(x) 1[h != 0] prod_j W_j(psi_j(x))`,
where `cong` collects the congruences of `T_sigma` (`L` odd,
`L = L' mod 2 Delta`, `Delta | h`, `v_i = L` and `v_i + h = L' mod Delta`),
and the weights carry the interval of each form. `Ssum_split` writes
`Ssum` as nested sums over `L, L', h` and the four `v_i`.
-/

open Finset

namespace Review.Lemma1

open Review.Almost

noncomputable def congA (Δ : ℕ) (L L' h : ℤ) : ℂ :=
  if Odd L ∧ ((2 * Δ : ℕ) : ℤ) ∣ L - L' ∧ (Δ : ℤ) ∣ h then 1 else 0

noncomputable def congV (Δ : ℕ) (L L' h v : ℤ) : ℂ :=
  if (Δ : ℤ) ∣ v - L ∧ (Δ : ℤ) ∣ v + h - L' then 1 else 0

noncomputable def hne (h : ℤ) : ℂ := if h ≠ 0 then 1 else 0

noncomputable def cong (Δ : ℕ) (x : Fin 7 → ℤ) : ℂ :=
  congA Δ (x 0) (x 1) (x 2) * ∏ i : Fin 4, congV Δ (x 0) (x 1) (x 2) (x (vi i))

/-- `1[a <= n <= b]`. -/
noncomputable def indI (a b : ℝ) (n : ℤ) : ℂ := if a ≤ n ∧ (n : ℝ) ≤ b then 1 else 0

/-- The interval of form `j`: `2L-1` in `[14Y-1, 14.2Y-1]`, `2v-1` and
`2(v+h)-1` in `[5Y-1, 5.2Y-1]`, `2L-4v-1` and `2L'-4(v+h)-1` in
`[3.6Y-1, 4.2Y-1]`. -/
noncomputable def jlo (Y : ℝ) (j : Fin 18) : ℝ :=
  if j.val < 2 then 14 * Y - 1 else if (j.val - 2) % 2 = 0 then 5 * Y - 1 else 3.6 * Y - 1

noncomputable def jhi (Y : ℝ) (j : Fin 18) : ℝ :=
  if j.val < 2 then 14.2 * Y - 1 else if (j.val - 2) % 2 = 0 then 5.2 * Y - 1 else 4.2 * Y - 1

/-- `lambda` and `C_z` on the integers. -/
noncomputable def wl (n : ℤ) : ℂ := (lam n.toNat : ℂ)
noncomputable def wc (z : ℕ) (n : ℤ) : ℂ := (Cz z n.toNat : ℂ)

/-- The weights of `T_sigma`, with intervals. -/
noncomputable def Wσ (z : ℕ) (Y : ℝ) (σ : Fin 4 × Fin 2 → Bool) (j : Fin 18) (n : ℤ) : ℂ :=
  (if lamForm σ j then wl n else wc z n) * indI (jlo Y j) (jhi Y j) n

/-- The box sum. -/
noncomputable def Ssum (Δ N1 : ℕ) (W : Fin 18 → ℤ → ℂ) : ℂ :=
  ∑ x ∈ boxZ 7 N1, cong Δ x * hne (x 2) * ∏ j, W j (psiZ Mf x j)

theorem mk7_vi (L L' h : ℤ) (v : Fin 4 → ℤ) (i : Fin 4) : mk7 L L' h v (vi i) = v i := by
  fin_cases i <;> rfl

/-- `Ssum` as nested sums. -/
theorem Ssum_split (Δ N1 : ℕ) (W : Fin 18 → ℤ → ℂ) :
    Ssum Δ N1 W = ∑ L ∈ Icc (-(N1 : ℤ)) N1, ∑ L' ∈ Icc (-(N1 : ℤ)) N1, ∑ h ∈ Icc (-(N1 : ℤ)) N1,
      (congA Δ L L' h * hne h * (W 0 (2 * L - 1) * W 1 (2 * L' - 1))) *
        ∏ i : Fin 4, ∑ v ∈ Icc (-(N1 : ℤ)) N1, congV Δ L L' h v *
          (W ⟨2 + 4 * i.val, by omega⟩ (2 * v - 1) * W ⟨3 + 4 * i.val, by omega⟩ (2 * L - 4 * v - 1) *
           W ⟨4 + 4 * i.val, by omega⟩ (2 * (v + h) - 1) *
           W ⟨5 + 4 * i.val, by omega⟩ (2 * L' - 4 * (v + h) - 1)) := by
  unfold Ssum
  rw [box_mk7]
  rw [← box_split N1 (fun L L' h => congA Δ L L' h * hne h * (W 0 (2 * L - 1) * W 1 (2 * L' - 1)))
    (fun i L L' h v => congV Δ L L' h v *
          (W ⟨2 + 4 * i.val, by omega⟩ (2 * v - 1) * W ⟨3 + 4 * i.val, by omega⟩ (2 * L - 4 * v - 1) *
           W ⟨4 + 4 * i.val, by omega⟩ (2 * (v + h) - 1) *
           W ⟨5 + 4 * i.val, by omega⟩ (2 * L' - 4 * (v + h) - 1)))]
  refine sum_congr rfl fun x _ => ?_
  have hc : cong Δ (mk7 (x 0) (x 1) (x 2) (fun i => x (vi i))) =
      congA Δ (x 0) (x 1) (x 2) * ∏ i : Fin 4, congV Δ (x 0) (x 1) (x 2) (x (vi i)) := by
    unfold cong; simp only [mk7_vi]; rfl
  have h2 : mk7 (x 0) (x 1) (x 2) (fun i => x (vi i)) 2 = x 2 := rfl
  rw [hc, h2, prod18]
  simp only [(psiZ_01 _ _ _ _).1, (psiZ_01 _ _ _ _).2, (psiZ_slot _ _ _ _ _).1,
    (psiZ_slot _ _ _ _ _).2.1, (psiZ_slot _ _ _ _ _).2.2.1, (psiZ_slot _ _ _ _ _).2.2.2,
    prod_mul_distrib]
  ring

theorem lamForm_slot (σ : Fin 4 × Fin 2 → Bool) (i : Fin 4) :
    lamForm σ ⟨2 + 4 * i.val, by omega⟩ = !σ (i, 0) ∧ lamForm σ ⟨3 + 4 * i.val, by omega⟩ = !σ (i, 0) ∧
    lamForm σ ⟨4 + 4 * i.val, by omega⟩ = !σ (i, 1) ∧ lamForm σ ⟨5 + 4 * i.val, by omega⟩ = !σ (i, 1) := by
  fin_cases i <;> simp [lamForm] <;> rfl

theorem jlo_slot (Y : ℝ) (i : Fin 4) :
    jlo Y ⟨2 + 4 * i.val, by omega⟩ = 5 * Y - 1 ∧ jhi Y ⟨2 + 4 * i.val, by omega⟩ = 5.2 * Y - 1 ∧
    jlo Y ⟨3 + 4 * i.val, by omega⟩ = 3.6 * Y - 1 ∧ jhi Y ⟨3 + 4 * i.val, by omega⟩ = 4.2 * Y - 1 ∧
    jlo Y ⟨4 + 4 * i.val, by omega⟩ = 5 * Y - 1 ∧ jhi Y ⟨4 + 4 * i.val, by omega⟩ = 5.2 * Y - 1 ∧
    jlo Y ⟨5 + 4 * i.val, by omega⟩ = 3.6 * Y - 1 ∧ jhi Y ⟨5 + 4 * i.val, by omega⟩ = 4.2 * Y - 1 := by
  fin_cases i <;> simp [jlo, jhi]

/-- `W z b L v` (real) as complex weights on the two forms of a slot. -/
theorem W_cast (z : ℕ) (b : Bool) (L a : ℕ) (ha : 1 ≤ a) (hL : 4 * a + 1 ≤ 2 * L) :
    ((W z b L a : ℝ) : ℂ) = (if !b then wl (2 * (a : ℤ) - 1) else wc z (2 * (a : ℤ) - 1)) *
      (if !b then wl (2 * (L : ℤ) - 4 * a - 1) else wc z (2 * (L : ℤ) - 4 * a - 1)) := by
  have e1 : (2 * (a : ℤ) - 1).toNat = 2 * a - 1 := by omega
  have e2 : (2 * (L : ℤ) - 4 * a - 1).toNat = 2 * L - 4 * a - 1 := by omega
  unfold W B Bz wl wc
  cases b <;> simp [e1, e2]

theorem indI_ne {a b : ℝ} {n : ℤ} (h : indI a b n ≠ 0) : a ≤ n ∧ (n : ℝ) ≤ b := by
  unfold indI at h; split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

theorem indI_one {a b : ℝ} {n : ℤ} (h1 : a ≤ n) (h2 : (n : ℝ) ≤ b) : indI a b n = 1 := by
  unfold indI; rw [if_pos ⟨h1, h2⟩]

theorem nat_mod_of_dvd {Δ a L : ℕ} (h : (Δ : ℤ) ∣ (a : ℤ) - L) : a % Δ = L % Δ :=
  (Nat.modEq_iff_dvd.mpr h : L ≡ a [MOD Δ]).symm

theorem dvd_of_nat_mod {Δ a L : ℕ} (h : a % Δ = L % Δ) : (Δ : ℤ) ∣ (a : ℤ) - L :=
  dvd_sub_comm.mp (Nat.modEq_iff_dvd.mp (h : a ≡ L [MOD Δ]))

/-- One slot's inner sum of `T_sigma` as a sum over `v` in the box. -/
theorem inner_factor {X z N1 : ℕ} (σ : Fin 4 × Fin 2 → Bool) (i : Fin 4) {L L' : ℕ} (h : ℤ)
    (hN1 : 2.6 * Y X ≤ N1) (hX : 2.6 * Y X < 2 * X + 1) (hY1 : 1 ≤ Y X)
    (hL : 7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X) (hL' : 7 * Y X ≤ L' ∧ (L' : ℝ) ≤ 7.1 * Y X) :
    ((∑ p ∈ VV X L L', (if (p.2 : ℤ) - p.1 = h then 1 else 0) *
        (W z (σ (i, 0)) L p.1 * W z (σ (i, 1)) L' p.2) : ℝ) : ℂ) =
      ∑ v ∈ Icc (-(N1 : ℤ)) N1, congV (Δ X) L L' h v *
        (Wσ z (Y X) σ ⟨2 + 4 * i.val, by omega⟩ (2 * v - 1) *
         Wσ z (Y X) σ ⟨3 + 4 * i.val, by omega⟩ (2 * L - 4 * v - 1) *
         Wσ z (Y X) σ ⟨4 + 4 * i.val, by omega⟩ (2 * (v + h) - 1) *
         Wσ z (Y X) σ ⟨5 + 4 * i.val, by omega⟩ (2 * L' - 4 * (v + h) - 1)) := by
  classical
  obtain ⟨l0, l1, l2, l3⟩ := lamForm_slot σ i
  obtain ⟨j0, j1, j2, j3, j4, j5, j6, j7⟩ := jlo_slot (Y X) i
  simp only [Wσ, l0, l1, l2, l3, j0, j1, j2, j3, j4, j5, j6, j7]
  push_cast
  set Yv := Y X
  -- facts about members of vset
  have vmem : ∀ {L0 a : ℕ}, a ∈ vset X L0 →
      2.5 * Yv ≤ a ∧ (a : ℝ) ≤ 2.6 * Yv ∧ a % Δ X = L0 % Δ X := by
    intro L0 a ha
    exact (mem_filter.mp ha).2
  -- the value identity on a nonzero term
  have value : ∀ a b : ℕ, a ∈ vset X L → b ∈ vset X L' → (b : ℤ) - a = h →
      ((W z (σ (i, 0)) L a : ℝ) : ℂ) * ((W z (σ (i, 1)) L' b : ℝ) : ℂ) =
      congV (Δ X) L L' h a *
        ((if !σ (i, 0) then wl (2 * (a : ℤ) - 1) else wc z (2 * (a : ℤ) - 1)) *
          indI (5 * Yv - 1) (5.2 * Yv - 1) (2 * (a : ℤ) - 1) *
         ((if !σ (i, 0) then wl (2 * (L : ℤ) - 4 * a - 1) else wc z (2 * (L : ℤ) - 4 * a - 1)) *
          indI (3.6 * Yv - 1) (4.2 * Yv - 1) (2 * (L : ℤ) - 4 * a - 1)) *
         ((if !σ (i, 1) then wl (2 * ((a : ℤ) + h) - 1) else wc z (2 * ((a : ℤ) + h) - 1)) *
          indI (5 * Yv - 1) (5.2 * Yv - 1) (2 * ((a : ℤ) + h) - 1)) *
         ((if !σ (i, 1) then wl (2 * (L' : ℤ) - 4 * ((a : ℤ) + h) - 1)
            else wc z (2 * (L' : ℤ) - 4 * ((a : ℤ) + h) - 1)) *
          indI (3.6 * Yv - 1) (4.2 * Yv - 1) (2 * (L' : ℤ) - 4 * ((a : ℤ) + h) - 1))) := by
    intro a b ha hb hab
    obtain ⟨a1, a2, a3⟩ := vmem ha
    obtain ⟨b1, b2, b3⟩ := vmem hb
    have hb' : (a : ℤ) + h = b := by linarith
    rw [hb']
    have d1 := dvd_of_nat_mod a3
    have d2 : (Δ X : ℤ) ∣ (a : ℤ) + h - L' := by
      rw [show (a : ℤ) + h - L' = (b : ℤ) - L' by linarith]; exact dvd_of_nat_mod b3
    have cv : congV (Δ X) L L' h a = 1 := by
      unfold congV; rw [if_pos ⟨d1, d2⟩]
    rw [cv, W_cast z _ L a (by
        have : (1 : ℝ) ≤ a := by linarith
        exact_mod_cast this) (by
        have : (4 * a + 1 : ℝ) ≤ 2 * L := by linarith
        exact_mod_cast this),
      W_cast z _ L' b (by
        have : (1 : ℝ) ≤ b := by linarith
        exact_mod_cast this) (by
        have : (4 * b + 1 : ℝ) ≤ 2 * L' := by linarith
        exact_mod_cast this)]
    rw [indI_one (by push_cast; linarith) (by push_cast; linarith),
      indI_one (by push_cast; linarith) (by push_cast; linarith),
      indI_one (by push_cast; linarith) (by push_cast; linarith),
      indI_one (by push_cast; linarith) (by push_cast; linarith)]
    ring
  have prodne : ∀ {a b c d e : ℂ}, a * (b * c * d * e) ≠ 0 → a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 := by
    intro a b c d e hh
    simp only [mul_ne_zero_iff] at hh
    tauto
  refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1 : ℤ)) ?_ ?_ ?_ ?_
  · intro p hp _
    obtain ⟨a1, a2, -⟩ := vmem (mem_product.mp hp).1
    refine mem_Icc.mpr ⟨by have : (0 : ℤ) ≤ p.1 := by positivity
                           linarith, ?_⟩
    have : (p.1 : ℝ) ≤ N1 := by linarith
    exact_mod_cast this
  · intro p hp fp q hq fq e
    have cp : (p.2 : ℤ) - p.1 = h := by
      by_contra hc; exact fp (by simp [hc])
    have cq : (q.2 : ℤ) - q.1 = h := by
      by_contra hc; exact fq (by simp [hc])
    have e1 : p.1 = q.1 := by exact_mod_cast e
    have e2 : (p.2 : ℤ) = q.2 := by rw [show (p.1 : ℤ) = q.1 from e] at cp; linarith
    exact Prod.ext e1 (by exact_mod_cast e2)
  · intro v hv gv
    obtain ⟨g1, g2, -, g4, -⟩ := prodne gv
    have g2' := indI_ne (right_ne_zero_of_mul g2)
    have g4' := indI_ne (right_ne_zero_of_mul g4)
    have cvv : (Δ X : ℤ) ∣ v - L ∧ (Δ X : ℤ) ∣ v + h - L' := by
      unfold congV at g1; split_ifs at g1 with hc
      · exact hc
      · exact absurd rfl g1
    push_cast at g2' g4'
    have v1 : 1 ≤ v := by
      have : (1 : ℝ) ≤ v := by linarith
      exact_mod_cast this
    have w1 : 1 ≤ v + h := by
      have : (1 : ℝ) ≤ v + h := by linarith
      exact_mod_cast this
    have ev : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (by omega)
    have ew : (((v + h).toNat : ℕ) : ℤ) = v + h := Int.toNat_of_nonneg (by omega)
    have evR : ((v.toNat : ℕ) : ℝ) = v := by exact_mod_cast ev
    have ewR : (((v + h).toNat : ℕ) : ℝ) = v + h := by exact_mod_cast ew
    have ma : v.toNat ∈ vset X L := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_, ?_, ?_⟩
      · have : ((v.toNat : ℕ) : ℝ) < 2 * X + 1 := by rw [evR]; linarith
        exact_mod_cast this
      · rw [evR]; linarith
      · rw [evR]; linarith
      · exact nat_mod_of_dvd (by rw [ev]; exact cvv.1)
    have mb : (v + h).toNat ∈ vset X L' := by
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_, ?_, ?_⟩
      · have : (((v + h).toNat : ℕ) : ℝ) < 2 * X + 1 := by rw [ewR]; push_cast at g4'; linarith
        exact_mod_cast this
      · rw [ewR]; linarith
      · rw [ewR]; linarith
      · exact nat_mod_of_dvd (by rw [ew]; exact cvv.2)
    have dif : (((v + h).toNat : ℕ) : ℤ) - ((v.toNat : ℕ) : ℤ) = h := by omega
    refine ⟨(v.toNat, (v + h).toNat), mem_product.mpr ⟨ma, mb⟩, ?_, ?_⟩
    · intro hz
      simp only [if_pos dif, Complex.ofReal_one, one_mul] at hz
      rw [value v.toNat (v + h).toNat ma mb dif, ev] at hz
      exact gv hz
    · simp only; omega
  · intro p hp fp
    have cp : (p.2 : ℤ) - p.1 = h := by
      by_contra hc; exact fp (by simp [hc])
    simp only [if_pos cp, Complex.ofReal_one, one_mul]
    exact value p.1 p.2 (mem_product.mp hp).1 (mem_product.mp hp).2 cp

theorem lamForm_01 (σ : Fin 4 × Fin 2 → Bool) : lamForm σ 0 = true ∧ lamForm σ 1 = true := by
  simp [lamForm]

/-- A sum over a finset of naturals as a sum over integers. -/
theorem sum_nat_int {S : Finset ℕ} {T : Finset ℤ} (hST : ∀ n ∈ S, (n : ℤ) ∈ T) (f : ℕ → ℂ)
    (g : ℤ → ℂ) (hfg : ∀ n ∈ S, f n = g n) (hg : ∀ m ∈ T, g m ≠ 0 → ∃ n ∈ S, (n : ℤ) = m) :
    ∑ n ∈ S, f n = ∑ m ∈ T, g m := by
  classical
  rw [sum_congr rfl hfg]
  rw [show ∑ n ∈ S, g (n : ℤ) = ∑ m ∈ S.map Nat.castEmbedding, g m by
    rw [sum_map]; rfl]
  refine sum_subset (fun m hm => ?_) (fun m hm hn => ?_)
  · obtain ⟨n, hn, rfl⟩ := mem_map.mp hm; exact hST n hn
  · by_contra h0
    obtain ⟨n, hnS, rfl⟩ := hg m hm h0
    exact hn (mem_map.mpr ⟨n, hnS, rfl⟩)

/-- `T_sigma` is the box sum `Ssum` (for `X` large). -/
theorem Tσ_eq {X z N1 : ℕ} (σ : Fin 4 × Fin 2 → Bool)
    (hY : 10 ≤ Y X) (hN1a : 7.1 * Y X ≤ N1) (hX : 8 * Y X < X) :
    ((Tσ z X σ : ℝ) : ℂ) = Ssum (Δ X) N1 (Wσ z (Y X) σ) := by
  classical
  rw [Ssum_split]
  obtain ⟨l0, l1⟩ := lamForm_01 σ
  have j01 : jlo (Y X) 0 = 14 * Y X - 1 ∧ jhi (Y X) 0 = 14.2 * Y X - 1 ∧
      jlo (Y X) 1 = 14 * Y X - 1 ∧ jhi (Y X) 1 = 14.2 * Y X - 1 := by simp [jlo, jhi]
  simp only [Wσ, l0, l1, if_true, j01.1, j01.2.1, j01.2.2.1, j01.2.2.2]
  have inner_eq : ∀ L L' h, Review.Almost.Inner z X L L' h σ = ∏ i : Fin 4,
      ∑ p ∈ VV X L L', (if (p.2 : ℤ) - p.1 = h then 1 else 0) *
        (W z (σ (i, 0)) L p.1 * W z (σ (i, 1)) L' p.2) := fun L L' h =>
    (prod_univ_sum (fun _ => VV X L L') (fun i p => (if (p.2 : ℤ) - p.1 = h then (1 : ℝ) else 0) *
        (W z (σ (i, 0)) L p.1 * W z (σ (i, 1)) L' p.2))).symm
  unfold Tσ
  simp only [inner_eq]
  push_cast
  set Yv := Y X
  have hXR : (8 : ℝ) * Yv < X := hX
  -- the slot factors vanish when |h| > Y/10
  have far : ∀ (L L' h : ℤ), 0.1 * Yv < |(h : ℝ)| → ∀ i : Fin 4,
      ∑ v ∈ Icc (-(N1 : ℤ)) N1, congV (Δ X) L L' h v *
        (Wσ z Yv σ ⟨2 + 4 * i.val, by omega⟩ (2 * v - 1) *
         Wσ z Yv σ ⟨3 + 4 * i.val, by omega⟩ (2 * L - 4 * v - 1) *
         Wσ z Yv σ ⟨4 + 4 * i.val, by omega⟩ (2 * (v + h) - 1) *
         Wσ z Yv σ ⟨5 + 4 * i.val, by omega⟩ (2 * L' - 4 * (v + h) - 1)) = 0 := by
    intro L L' h hh i
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨j0, j1, -, -, j4, j5, -, -⟩ := jlo_slot Yv i
    by_contra hne0
    have p5 : ∀ {a b c d e : ℂ}, a * (b * c * d * e) ≠ 0 → b ≠ 0 ∧ d ≠ 0 := by
      intro a b c d e hh
      simp only [mul_ne_zero_iff] at hh
      tauto
    obtain ⟨a, c⟩ := p5 hne0
    simp only [Wσ, j0, j1, j4, j5] at a c
    have a' := indI_ne (right_ne_zero_of_mul a)
    have c' := indI_ne (right_ne_zero_of_mul c)
    push_cast at a' c'
    have : |(h : ℝ)| ≤ 0.1 * Yv := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  -- membership facts
  have Lmem : ∀ n : ℕ, n ∈ Lset X ↔ 7 * Yv ≤ n ∧ (n : ℝ) ≤ 7.1 * Yv ∧ Odd n := by
    intro n
    constructor
    · intro hn; exact (mem_filter.mp hn).2
    · intro hn
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hn⟩
      have : (n : ℝ) < 2 * X + 1 := by linarith
      exact_mod_cast this
  have hN1 : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _
  have Lin : ∀ n ∈ Lset X, (n : ℤ) ∈ Icc (-(N1 : ℤ)) N1 := by
    intro n hn
    obtain ⟨a1, a2, -⟩ := (Lmem n).mp hn
    refine mem_Icc.mpr ⟨by have : (0 : ℤ) ≤ n := by positivity
                           linarith, ?_⟩
    have : (n : ℝ) ≤ N1 := by linarith
    exact_mod_cast this
  -- conditions forced by a nonzero term
  have Lcond : ∀ m : ℤ, wl (2 * m - 1) * indI (14 * Yv - 1) (14.2 * Yv - 1) (2 * m - 1) ≠ 0 →
      Odd m → ∃ n ∈ Lset X, (n : ℤ) = m := by
    intro m hm hodd
    have := indI_ne (right_ne_zero_of_mul hm)
    push_cast at this
    have m0 : 0 ≤ m := by
      have : (0 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    refine ⟨m.toNat, (Lmem _).mpr ⟨?_, ?_, ?_⟩, Int.toNat_of_nonneg m0⟩
    · have e : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg m0
      rw [e]; linarith
    · have e : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg m0
      rw [e]; linarith
    · have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg m0
      rw [← this] at hodd
      exact_mod_cast hodd
  have Δ1 : 1 ≤ Δ X := Δ_pos X
  -- a nonzero box term forces both L and L' into Lset
  have termL : ∀ (m m' h : ℤ) (Q : ℂ),
      congA (Δ X) m m' h * hne h *
        (wl (2 * m - 1) * indI (14 * Yv - 1) (14.2 * Yv - 1) (2 * m - 1) *
          (wl (2 * m' - 1) * indI (14 * Yv - 1) (14.2 * Yv - 1) (2 * m' - 1))) * Q ≠ 0 →
      (∃ n ∈ Lset X, (n : ℤ) = m) ∧ (∃ n ∈ Lset X, (n : ℤ) = m') := by
    intro m m' h Q hq
    have ca : congA (Δ X) m m' h ≠ 0 := by intro e; apply hq; rw [e]; ring
    have w0 : wl (2 * m - 1) * indI (14 * Yv - 1) (14.2 * Yv - 1) (2 * m - 1) ≠ 0 := by
      intro e; apply hq; rw [e]; ring
    have w1 : wl (2 * m' - 1) * indI (14 * Yv - 1) (14.2 * Yv - 1) (2 * m' - 1) ≠ 0 := by
      intro e; apply hq; rw [e]; ring
    unfold congA at ca
    split_ifs at ca with hc
    swap; exact absurd rfl ca
    obtain ⟨odd, d2, -⟩ := hc
    have odd' : Odd m' := by
      obtain ⟨c, hc⟩ := d2
      obtain ⟨k, hk⟩ := odd
      exact ⟨k - Δ X * c, by push_cast at hc; linarith⟩
    exact ⟨Lcond m w0 odd, Lcond m' w1 odd'⟩
  refine sum_nat_int Lin _ _ (fun n hn => ?_) (fun m hm hg => ?_)
  · refine sum_nat_int Lin _ _ (fun n' hn' => ?_) (fun m' hm' hg' => ?_)
    · -- level 3: the sums over h
      obtain ⟨a1, a2, aodd⟩ := (Lmem n).mp hn
      obtain ⟨b1, b2, bodd⟩ := (Lmem n').mp hn'
      have hsub : Hsm X ⊆ Icc (-(N1 : ℤ)) N1 := by
        intro h hh
        obtain ⟨-, -, hb⟩ := mem_filter.mp hh
        have := abs_le.mp hb
        refine mem_Icc.mpr ⟨?_, ?_⟩
        · have : (-(N1 : ℝ)) ≤ h := by linarith
          exact_mod_cast this
        · have : (h : ℝ) ≤ N1 := by linarith
          exact_mod_cast this
      symm
      rw [← sum_subset hsub ?_]
      · refine sum_congr rfl fun h hh => ?_
        obtain ⟨-, h0, hb⟩ := mem_filter.mp hh
        have hn1 : (1 : ℝ) ≤ n := by linarith
        have hn1' : (1 : ℝ) ≤ n' := by linarith
        have bl : ∀ k : ℕ, (1 : ℝ) ≤ k → 7 * Yv ≤ k → (k : ℝ) ≤ 7.1 * Yv →
            wl (2 * (k : ℤ) - 1) * indI (14 * Yv - 1) (14.2 * Yv - 1) (2 * (k : ℤ) - 1) =
              ((bL k : ℝ) : ℂ) := by
          intro k k1 k2 k3
          rw [indI_one (by push_cast; linarith) (by push_cast; linarith), mul_one]
          unfold wl bL
          congr 2
          have : (1 : ℤ) ≤ k := by exact_mod_cast k1
          omega
        rw [bl n hn1 a1 a2, bl n' hn1' b1 b2]
        have hh1 : hne h = 1 := by unfold hne; rw [if_pos h0]
        have cj : congA (Δ X) n n' h = ((Jw X n n' h : ℝ) : ℂ) := by
          unfold congA Jw
          have e : (Odd (n : ℤ) ∧ ((2 * Δ X : ℕ) : ℤ) ∣ (n : ℤ) - n' ∧ (Δ X : ℤ) ∣ h) ↔
              ((n : ℤ) ≡ n' [ZMOD (2 * Δ X : ℕ)] ∧ ((Δ X : ℕ) : ℤ) ∣ h) := by
            rw [Int.modEq_iff_dvd, dvd_sub_comm]
            constructor
            · rintro ⟨-, a, b⟩; exact ⟨a, b⟩
            · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast aodd, a, b⟩
          by_cases hc : (Odd (n : ℤ) ∧ ((2 * Δ X : ℕ) : ℤ) ∣ (n : ℤ) - n' ∧ (Δ X : ℤ) ∣ h)
          · rw [if_pos hc, if_pos (e.mp hc)]; simp
          · rw [if_neg hc, if_neg (mt e.mpr hc)]; simp
        rw [hh1, cj, mul_one]
        refine congrArg₂ (· * ·) (by ring) (prod_congr rfl fun i _ => ?_)
        have IF := inner_factor (z := z) (N1 := N1) σ i (L := n) (L' := n') h (by linarith)
          (by linarith) (by linarith) ⟨a1, a2⟩ ⟨b1, b2⟩
        simp only [Wσ] at IF
        push_cast at IF
        exact IF.symm
      · intro h hI hnot
        by_cases h0 : h = 0
        · subst h0; unfold hne; simp
        · have far' : 0.1 * Yv < |(h : ℝ)| := by
            by_contra hle
            push Not at hle
            apply hnot
            refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, h0, hle⟩
            · have := (abs_le.mp hle).1
              have : (-(2 * X : ℕ) : ℝ) ≤ h := by push_cast; linarith
              exact_mod_cast this
            · have := (abs_le.mp hle).2
              have : (h : ℝ) ≤ (2 * X : ℕ) := by push_cast; linarith
              exact_mod_cast this
          rw [Finset.prod_eq_zero (i := (0 : Fin 4)) (mem_univ _) ?_]
          · ring
          · have := far n n' h far' 0
            simp only [Wσ] at this
            exact this
    · obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hg'
      exact (termL _ _ _ _ hh).2
  · obtain ⟨L', -, hL'⟩ := exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hL'
    exact (termL _ _ _ _ hh).1

end Review.Lemma1
