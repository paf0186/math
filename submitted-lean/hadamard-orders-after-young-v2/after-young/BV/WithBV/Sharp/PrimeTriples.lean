/- Source: claude-review-cutoff, ReviewMoments.lean. -/
import WithBV.Sharp.ProgressionLower

open Real Finset Young
namespace ReviewMoments

/-! ## The sets of smaller-full.tex Appendix A-B -/

open Young

/-- Appendix A pairs: odd `u ∈ [Y,2Y]`, `v ∈ [2Y,3Y]` with `2u-1`, `2v-1`,
`2(u+2v)-1` prime. -/
noncomputable def pairSet (Y : ℝ) : Finset (ℕ × ℕ) :=
  ((Icc ⌈Y⌉₊ ⌊2 * Y⌋₊) ×ˢ (Icc ⌈2 * Y⌉₊ ⌊3 * Y⌋₊)).filter
    (fun z => Odd z.1 ∧ Odd z.2 ∧ (2 * z.1 - 1).Prime ∧ (2 * z.2 - 1).Prime ∧
      (2 * (z.1 + 2 * z.2) - 1).Prime)

/-- The class `2u L⁻¹ - 1 (mod 2^(l+1))` of the large prime `q` (D (4.4)). -/
def resid (l u v : ℕ) : ℕ :=
  ((2 * u : ZMod (2 ^ (l + 1))) * ((u + 2 * v : ℕ) : ZMod (2 ^ (l + 1)))⁻¹ - 1).val

/-- The triples counted by `T(n)`. -/
noncomputable def tripleSet (Z Y : ℝ) (l : ℕ) : Finset Triple :=
  (pairSet Y).biUnion (fun z =>
    (progPrimes (Z / Y) (2 ^ (l + 1)) (resid l z.1 z.2)).image (fun q => (⟨z.1, z.2, q⟩ : Triple)))

/-- Appendix A counts pairs for positive `Y` with `log log Y ≥ 10^12`. -/
def PairCountHyp : Prop :=
  ∀ Y : ℝ, 0 < Y → (10 : ℝ) ^ 12 ≤ Real.log (Real.log Y) →
    2.20 * Y ^ 2 / Real.log Y ^ 3 ≤ (pairSet Y).card

/-- Appendices B-C, conclusion: `Σ_n T(n)^2 ≤ 34000000 A^2/Z`, with
`Σ_n T(n)^2 = |T| + |collisions T|` (`Young.tripleMoment`). -/
def MomentHyp : Prop :=
  ∀ (Z Y : ℝ) (l : ℕ), Y = Real.exp (Real.sqrt (Real.log Z)) →
    Real.sqrt (Real.log Z) ≤ 2 ^ l → (2 : ℝ) ^ l ≤ 2 * Real.sqrt (Real.log Z) →
    (10 : ℝ) ^ 12 ≤ Real.log (Real.log Y) →
    (((tripleSet Z Y l).card : ℝ) + (collisions (tripleSet Z Y l)).card) * Z ≤
      34000000 * (Z * Y / (2 ^ l * Real.log Z * Real.log Y ^ 3)) ^ 2

lemma resid_odd (l u v : ℕ) : Odd (resid l u v) := by
  set n := 2 ^ (l + 1)
  set w : ZMod n := (2 * u : ZMod n) * ((u + 2 * v : ℕ) : ZMod n)⁻¹
  have h : ((resid l u v + 1 : ℕ) : ZMod n) = 2 * ((u : ZMod n) * ((u + 2 * v : ℕ) : ZMod n)⁻¹) := by
    unfold resid
    rw [Nat.cast_succ, ZMod.natCast_zmod_val]; push_cast; ring
  -- resid + 1 ≡ 2 * (something) mod 2^(l+1), so it is even
  have hn : NeZero n := ⟨by positivity⟩
  set c := ((u : ZMod n) * ((u + 2 * v : ℕ) : ZMod n)⁻¹).val
  have hc : ((resid l u v + 1 : ℕ) : ZMod n) = ((2 * c : ℕ) : ZMod n) := by
    rw [h, Nat.cast_mul, ZMod.natCast_zmod_val]; push_cast; ring
  rw [ZMod.natCast_eq_natCast_iff'] at hc
  have h2 : 2 ∣ n := dvd_pow_self 2 (by omega)
  have : (resid l u v + 1) % 2 = (2 * c) % 2 := by
    rw [← Nat.mod_mod_of_dvd _ h2, hc, Nat.mod_mod_of_dvd _ h2]
  rw [Nat.odd_iff]; omega

lemma resid_coprime (l u v : ℕ) : (resid l u v).Coprime (2 ^ (l + 1)) :=
  Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr (resid_odd l u v))

/-- Members of `tripleSet` are valid triples with `Δ = 2^l`. -/
lemma tripleSet_valid {Z Y : ℝ} {l : ℕ} (hY : 1 ≤ Y) (hZY : 8 * Y < Z / Y) {t : Triple}
    (ht : t ∈ tripleSet Z Y l) : t.Valid (2 ^ l) := by
  unfold tripleSet at ht
  simp only [mem_biUnion, mem_image] at ht
  obtain ⟨⟨u, v⟩, hz, q, hq, rfl⟩ := ht
  simp only [pairSet, mem_filter, mem_product, mem_Icc] at hz
  obtain ⟨⟨⟨hu1, hu2⟩, hv1, hv2⟩, ou, ov, pu, pv, pl⟩ := hz
  simp only [progPrimes, mem_filter, mem_Ioc] at hq
  obtain ⟨⟨hq1, hq2⟩, pq, hqr⟩ := hq
  have Y0 : 0 < Y := by linarith
  have hu : (u : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp hu2
  have hv : (v : ℝ) ≤ 3 * Y := (Nat.le_floor_iff (by linarith)).mp hv2
  have hu' : Y ≤ u := (Nat.ceil_le).mp hu1
  have hv' : 2 * Y ≤ v := (Nat.ceil_le).mp hv1
  have hqZ : Z / Y < q := by
    have := (Nat.floor_lt (by nlinarith)).mp hq1
    exact_mod_cast this
  have hL : ((u + 2 * v : ℕ) : ℝ) < q := by push_cast; linarith
  have oq : Odd q := by
    rcases pq.eq_two_or_odd' with h2 | h2
    · exfalso; subst h2; push_cast at hL; linarith
    · exact h2
  refine ⟨ou, ov, oq, by exact_mod_cast (show (u : ℝ) ≤ v by linarith), pu, pv, pl, pq,
    by exact_mod_cast hL, ?_⟩
  -- residue: 2^(l+1) ∣ q L + 2v - u
  set n := 2 ^ (l + 1)
  have hLodd : Odd (u + 2 * v) := ou.add_even (even_two_mul v)
  have hLcop : (u + 2 * v).Coprime n :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hLodd)
  have hinv := ZMod.coe_mul_inv_eq_one (u + 2 * v) hLcop
  have hqz : (q : ZMod n) = (resid l u v : ZMod n) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hqr
  have hres : (resid l u v : ZMod n) = (2 * u : ZMod n) * ((u + 2 * v : ℕ) : ZMod n)⁻¹ - 1 := by
    unfold resid; rw [ZMod.natCast_zmod_val]
  have hle : u ≤ q * (u + 2 * v) + 2 * v := by nlinarith [oq.pos]
  show 2 * 2 ^ l ∣ Triple.side ⟨u, v, q⟩
  rw [show 2 * 2 ^ l = n by simp only [n, pow_succ]; ring]
  unfold Triple.side Triple.value Triple.L
  simp only
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
  push_cast
  rw [hqz, hres]
  have : ((u : ZMod n) + 2 * v) = ((u + 2 * v : ℕ) : ZMod n) := by push_cast; ring
  rw [this]
  have e : ((2 * u : ZMod n) * ((u + 2 * v : ℕ) : ZMod n)⁻¹ - 1) * ((u + 2 * v : ℕ) : ZMod n)
      = 2 * u * (((u + 2 * v : ℕ) : ZMod n) * ((u + 2 * v : ℕ) : ZMod n)⁻¹) -
          ((u + 2 * v : ℕ) : ZMod n) := by ring
  rw [e, hinv]; push_cast; ring

lemma tripleSet_card (Z Y : ℝ) (l : ℕ) :
    (tripleSet Z Y l).card = ∑ z ∈ pairSet Y, (progPrimes (Z / Y) (2 ^ (l + 1)) (resid l z.1 z.2)).card := by
  unfold tripleSet
  rw [card_biUnion]
  · apply sum_congr rfl; intro z _
    exact card_image_of_injective _ (fun a b h => by simpa using h)
  · intro z1 _ z2 _ hne
    rw [Function.onFun, disjoint_left]
    intro t h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨q1, _, rfl⟩ := h1
    obtain ⟨q2, _, e⟩ := h2
    apply hne
    simp only [Triple.mk.injEq] at e
    exact Prod.ext e.1.symm e.2.1.symm

lemma tripleSet_bounds {Z Y : ℝ} {l : ℕ} (hY : 1 ≤ Y) (hZY : 8 * Y < Z / Y) {t : Triple}
    (ht : t ∈ tripleSet Z Y l) :
    Y ≤ t.u ∧ (t.u : ℝ) ≤ 2 * Y ∧ 2 * Y ≤ t.v ∧ (t.v : ℝ) ≤ 3 * Y ∧
      Z / Y < t.q ∧ (t.q : ℝ) ≤ 2 * (Z / Y) := by
  unfold tripleSet at ht
  simp only [mem_biUnion, mem_image] at ht
  obtain ⟨⟨u, v⟩, hz, q, hq, rfl⟩ := ht
  simp only [pairSet, mem_filter, mem_product, mem_Icc] at hz
  obtain ⟨⟨⟨hu1, hu2⟩, hv1, hv2⟩, -⟩ := hz
  simp only [progPrimes, mem_filter, mem_Ioc] at hq
  obtain ⟨⟨hq1, hq2⟩, -⟩ := hq
  have Y0 : 0 < Y := by linarith
  have ZY0 : 0 < Z / Y := by nlinarith
  refine ⟨(Nat.ceil_le).mp hu1, (Nat.le_floor_iff (by linarith)).mp hu2,
    (Nat.ceil_le).mp hv1, (Nat.le_floor_iff (by linarith)).mp hv2, ?_, ?_⟩
  · exact_mod_cast (Nat.floor_lt ZY0.le).mp hq1
  · exact (Nat.le_floor_iff (by linarith)).mp hq2

/-- `PrimeData y k p` from the three inputs, given the size conditions that
smaller-full.tex Sec. 5 checks for each chosen prime. -/
theorem primeData_of (bmor : BMOR12) (pc : PairCountHyp) (mh : MomentHyp)
    (y : ℝ) (k p l : ℕ) (Z Y : ℝ) (hZ : Z = y / (1088 * p)) (hYd : Y = Real.exp (Real.sqrt (Real.log Z)))
    (hl1 : Real.sqrt (Real.log Z) ≤ 2 ^ l) (hl2 : (2 : ℝ) ^ l ≤ 2 * Real.sqrt (Real.log Z))
    (hkl : k ≤ l) (c1 : (10 : ℝ) ^ 12 ≤ Real.log (Real.log Y))
    (c2 : Real.exp (10 ^ 12) ≤ Z / Y)
    (c3 : ((2 ^ (l + 1) : ℕ) : ℝ) ≤ 5 * Real.sqrt (Real.log (Z / Y)))
    (c4 : 8 * Y < Z / Y) (c4b : 6 * Y ≤ Z) (c5 : 6 * Y ^ 2 * 2 ^ k ≤ p) (hp0 : 0 < p) :
    Young.Explicit.PrimeData y k p := by
  have Y0 : 0 < Y := by rw [hYd]; exact Real.exp_pos _
  have hY1 : 1 ≤ Y := by rw [hYd]; exact Real.one_le_exp (Real.sqrt_nonneg _)
  have ZY0 : 0 < Z / Y := lt_of_lt_of_le (Real.exp_pos _) c2
  have Z0 : 0 < Z := by
    have := mul_pos ZY0 Y0; rwa [div_mul_cancel₀ _ Y0.ne'] at this
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hy : y = 1088 * p * Z := by rw [hZ]; field_simp
  -- logarithms
  have lZY : 1 < Real.log (Z / Y) := by
    have : (1 : ℝ) < 10 ^ 12 := by norm_num
    have h := Real.log_le_log (Real.exp_pos _) c2
    rw [Real.log_exp] at h; linarith
  have lZ : Real.log (Z / Y) ≤ Real.log Z :=
    Real.log_le_log ZY0 (div_le_self Z0.le hY1)
  have lY : 0 < Real.log Y := by
    have h1 : 0 < Real.log (Real.log Y) := by linarith [show (0 : ℝ) < 10 ^ 12 by norm_num]
    by_contra hc; push_neg at hc
    have : Real.log (Real.log Y) ≤ 0 := by
      rcases hc.lt_or_eq with h | h
      · have := Real.log_neg_eq_log (Real.log Y)
        have hl1' : Real.log Y ≤ 0 := hc
        by_cases h0 : Real.log Y = 0
        · rw [h0, Real.log_zero]
        · have : -Real.log Y ≤ 1 := by
            have : Real.log Y ≥ -1 := by
              have := Real.log_nonneg hY1; linarith
            linarith
          rw [← Real.log_neg_eq_log]
          exact Real.log_nonpos (by linarith) this
      · rw [h, Real.log_zero]
    linarith
  set A : ℝ := Z * Y / (2 ^ l * Real.log Z * Real.log Y ^ 3) with hA
  have lZpos : 0 < Real.log Z := by linarith
  have A0 : 0 < A := by positivity
  refine ⟨l, tripleSet Z Y l, A, hkl, A0, ?_, ?_, ?_⟩
  · -- first moment
    have hpairs := pc Y Y0 c1
    have each : ∀ z ∈ pairSet Y, 0.99 * (Z / Y) / ((2 : ℝ) ^ l * Real.log (Z / Y)) ≤
        (progPrimes (Z / Y) (2 ^ (l + 1)) (resid l z.1 z.2)).card := by
      intro z _
      have := progression_lower bmor (Z / Y) c2 (2 ^ (l + 1)) (resid l z.1 z.2)
        (by have : 2 ≤ 2 ^ (l + 1) := Nat.le_self_pow (by omega) 2
            have h4 : 4 ≤ 2 ^ (l + 1) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (l + 1) := by
                  apply Nat.pow_le_pow_right (by norm_num)
                  by_contra hc; push_neg at hc
                  have hl0 : l = 0 := by omega
                  subst hl0
                  -- 2^0 = 1 ≥ sqrt(log Z) contradicts log Z > 1
                  have : 1 < Real.sqrt (Real.log Z) := by
                    rw [Real.lt_sqrt (by norm_num)]; linarith
                  norm_num at hl1; linarith
            exact h4)
        c3 (resid_coprime l z.1 z.2).symm.symm
      have htot : (Nat.totient (2 ^ (l + 1)) : ℝ) = 2 ^ l := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; push_cast; ring
      rwa [htot] at this
    rw [tripleSet_card]; push_cast
    have hsum : ((pairSet Y).card : ℝ) * (0.99 * (Z / Y) / ((2 : ℝ) ^ l * Real.log (Z / Y))) ≤
        ∑ z ∈ pairSet Y, ((progPrimes (Z / Y) (2 ^ (l + 1)) (resid l z.1 z.2)).card : ℝ) := by
      rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ each
    refine le_trans ?_ hsum
    have h1 : 0.99 * (Z / Y) / ((2 : ℝ) ^ l * Real.log Z) ≤
        0.99 * (Z / Y) / ((2 : ℝ) ^ l * Real.log (Z / Y)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left lZ (by positivity)
    have h2 : 2.15 * A ≤ (2.20 * Y ^ 2 / Real.log Y ^ 3) *
        (0.99 * (Z / Y) / ((2 : ℝ) ^ l * Real.log Z)) := by
      rw [hA]
      have : (2.20 * Y ^ 2 / Real.log Y ^ 3) * (0.99 * (Z / Y) / ((2 : ℝ) ^ l * Real.log Z))
          = 2.178 * (Z * Y / (2 ^ l * Real.log Z * Real.log Y ^ 3)) := by
        field_simp; ring
      rw [this]
      have : 0 ≤ Z * Y / (2 ^ l * Real.log Z * Real.log Y ^ 3) := by positivity
      nlinarith
    calc 2.15 * A ≤ (2.20 * Y ^ 2 / Real.log Y ^ 3) *
          (0.99 * (Z / Y) / ((2 : ℝ) ^ l * Real.log Z)) := h2
      _ ≤ (pairSet Y).card * (0.99 * (Z / Y) / ((2 : ℝ) ^ l * Real.log (Z / Y))) :=
          mul_le_mul hpairs h1
            (div_nonneg (mul_nonneg (by norm_num) ZY0.le) (mul_nonneg (by positivity) lZpos.le))
            (Nat.cast_nonneg _)
  · -- second moment
    have := mh Z Y l hYd hl1 hl2 c1
    rw [← hZ] ; exact this
  · intro t ht
    have v := tripleSet_valid hY1 c4 ht
    obtain ⟨hu1, hu2, hv1, hv2, hq1, hq2⟩ := tripleSet_bounds hY1 c4 ht
    have hval : ((p * t.value : ℕ) : ℝ) = p * ((t.q : ℝ) * (t.u + 2 * t.v) + 2 * t.v) := by
      unfold Triple.value Triple.L; push_cast; ring
    refine ⟨v, ?_, ?_, ?_⟩
    · rw [hval, hy]
      have : Z / Y * (5 * Y) = 5 * Z := by field_simp
      have hq0 : 0 ≤ (t.q : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul hq1.le (show 5 * Y ≤ (t.u : ℝ) + 2 * t.v by linarith) (by positivity) hq0]
    · rw [hval, hy]
      have : 2 * (Z / Y) * (8 * Y) = 16 * Z := by field_simp; ring
      have hqL : (t.q : ℝ) * (t.u + 2 * t.v) ≤ 2 * (Z / Y) * (8 * Y) :=
        mul_le_mul hq2 (by linarith) (by positivity) (by positivity)
      nlinarith
    · -- width
      unfold Triple.width
      have hlcm : t.u.lcm t.v ≤ t.u * t.v :=
        Nat.le_of_dvd (Nat.mul_pos v.ou.pos v.ov.pos) (Nat.lcm_dvd_mul _ _)
      have h1 : ((t.u.lcm t.v : ℕ) : ℝ) ≤ 6 * Y ^ 2 := by
        calc ((t.u.lcm t.v : ℕ) : ℝ) ≤ ((t.u * t.v : ℕ) : ℝ) := by exact_mod_cast hlcm
          _ = (t.u : ℝ) * t.v := by push_cast; ring
          _ ≤ (2 * Y) * (3 * Y) := mul_le_mul hu2 hv2 (by positivity) (by positivity)
          _ = 6 * Y ^ 2 := by ring
      have : ((8 * t.u.lcm t.v * 2 ^ k : ℕ) : ℝ) ≤ ((8 * p : ℕ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ 2 ^ k := by positivity
        nlinarith
      exact_mod_cast this

end ReviewMoments
