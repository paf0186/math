/- Source: claude-young-review, Review/Almost/MainTerm.lean. -/
import WithBV.Review.Almost.ModelSum
import WithBV.Review.Almost.Harmonic
import WithBV.Review.Almost.CRTCount

/-!
# The main term of the kernel sums (almost.tex Section 5)

The main terms `M_{r'}(t)` of the kernel sums, summed over the classes
`r' < W`, are at least `0.028 I M prod_p f_p(n)` where `I` is the kernel's
integral against `e^(s/Q)`: regroup by the class of `L` modulo `W`, count the
allowed class pairs by the Chinese remainder theorem, bound each harmonic
class sum below by Siegel-Walfisz and the PNT, and use
`c_z^2 prod_p K_p / phi(d)^2 = 4 prod_p f_p / Delta^2`.
-/

open Finset Real

namespace Review.Almost

theorem totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p0 s hp0 ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have pp0 : p0.Prime := hs p0 (mem_insert_self p0 s)
    have cop : Nat.Coprime p0 (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes pp0 (hs' q hq)).mpr (fun h => hp0 (h ▸ hq))
    rw [prod_insert hp0, prod_insert hp0, Nat.totient_mul cop, Nat.totient_prime pp0, ih hs']

theorem primesIn_prime {z p : ℕ} (hp : p ∈ primesIn 3 z) : p.Prime := (mem_filter.mp hp).2

theorem totient_dz (X z : ℕ) : (dz X z).totient = Δ X * ∏ p ∈ primesIn 3 z, (p - 1) := by
  unfold dz
  rw [Nat.totient_mul (cop_ΔW X z), Ws, totient_prod_primes _ fun p hp => primesIn_prime hp]
  congr 1
  obtain ⟨c, hc⟩ : ∃ c, Δ X = 2 ^ c := ⟨_, rfl⟩
  rw [hc, ← pow_succ', Nat.totient_prime_pow_succ Nat.prime_two]
  simp

theorem cz_eq (z : ℕ) (hz : 2 ≤ z) :
    cz z = 2 * ∏ p ∈ primesIn 3 z, ((p : ℝ) / (p - 1)) := by
  unfold cz
  have e : (range (z + 1)).filter Nat.Prime = insert 2 (primesIn 3 z) := by
    ext p; simp only [primesIn, mem_filter, mem_range, mem_insert, mem_Icc]; constructor
    · rintro ⟨h1, h2⟩
      by_cases h : p = 2
      · left; exact h
      · right; exact ⟨⟨by have := h2.two_le; omega, by omega⟩, h2⟩
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · subst h; exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, h3⟩
  have n2 : 2 ∉ primesIn 3 z := by simp [primesIn]
  rw [e, prod_insert n2]
  congr 1
  · norm_num
  · refine prod_congr rfl fun p hp => ?_
    have : (1 : ℝ) < p := by exact_mod_cast (primesIn_prime hp).one_lt
    field_simp

theorem cast_prod_sub_one (z : ℕ) :
    ((∏ p ∈ primesIn 3 z, (p - 1) : ℕ) : ℝ) = ∏ p ∈ primesIn 3 z, ((p : ℝ) - 1) := by
  rw [Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (primesIn_prime hp).one_lt.le]; simp

/-- `c_z^2 prod_p K_p(n) / phi(d)^2 = 4 prod_p f_p(n) / Delta^2`. -/
theorem density_identity (X z n : ℕ) (hz : 2 ≤ z) (hΔ : 1 ≤ Δ X) :
    cz z ^ 2 * (∏ p ∈ primesIn 3 z, Kn n p : ℕ) / ((dz X z).totient : ℝ) ^ 2 =
      4 * (∏ p ∈ primesIn 3 z, fK n p) / (Δ X : ℝ) ^ 2 := by
  rw [cz_eq z hz, totient_dz, Nat.cast_mul, cast_prod_sub_one, Nat.cast_prod]
  have hD : (0 : ℝ) < Δ X := by exact_mod_cast hΔ
  have hp1 : ∀ p ∈ primesIn 3 z, (p : ℝ) - 1 ≠ 0 := fun p hp => by
    have : (1 : ℝ) < p := by exact_mod_cast (primesIn_prime hp).one_lt
    linarith
  have P0 : ∏ p ∈ primesIn 3 z, ((p : ℝ) - 1) ≠ 0 := prod_ne_zero_iff.mpr hp1
  have key : (∏ p ∈ primesIn 3 z, ((p : ℝ) / (p - 1))) ^ 2 * ∏ p ∈ primesIn 3 z, (Kn n p : ℝ) =
      (∏ p ∈ primesIn 3 z, fK n p) * (∏ p ∈ primesIn 3 z, ((p : ℝ) - 1)) ^ 2 := by
    rw [← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    unfold fK
    have := hp1 p hp
    field_simp
  field_simp
  linear_combination 4 * key

/-- The starting point `L0` of the class of `L` modulo `d`: `-n` modulo
`2 Delta` and `a` modulo `W`. -/
noncomputable def L0 (X z n a : ℕ) : ℕ :=
  Nat.chineseRemainder (cop_ΔW X z) (2 * Δ X - n % (2 * Δ X)) a

theorem cong_iff (L n m : ℕ) (hm : 0 < m) (hn : n % m ≠ 0) :
    (L + n) % m = 0 ↔ L % m = m - n % m := by
  have h := Nat.add_mod L n m
  have a := Nat.mod_lt L hm
  have b := Nat.mod_lt n hm
  rcases lt_or_ge (L % m + n % m) m with c | c
  · rw [Nat.mod_eq_of_lt c] at h; omega
  · rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (show L % m + n % m - m < m by omega)] at h
    omega

theorem nmod_ne (X n : ℕ) (hn : Odd n) (hΔ : 1 ≤ Δ X) : n % (2 * Δ X) ≠ 0 := by
  intro h
  have : 2 ∣ n := (dvd_mul_right 2 (Δ X)).trans (Nat.dvd_of_mod_eq_zero h)
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr this)

theorem L0_mod (X z n a : ℕ) (hn : Odd n) (hΔ : 1 ≤ Δ X) :
    L0 X z n a % (2 * Δ X) = 2 * Δ X - n % (2 * Δ X) ∧ L0 X z n a % Ws z = a % Ws z := by
  obtain ⟨h1, h2⟩ := (Nat.chineseRemainder (cop_ΔW X z) (2 * Δ X - n % (2 * Δ X)) a).2
  refine ⟨?_, h2⟩
  unfold L0; rw [h1]
  have := nmod_ne X n hn hΔ
  exact Nat.mod_eq_of_lt (by omega)

/-- `L = L0 (mod d)` iff `L = -n (mod 2 Delta)` and `L = a (mod W)`. -/
theorem class_iff (X z n a L : ℕ) (hn : Odd n) (hΔ : 1 ≤ Δ X) :
    L % dz X z = L0 X z n a % dz X z ↔ (L + n) % (2 * Δ X) = 0 ∧ L % Ws z = a % Ws z := by
  have hm : 0 < 2 * Δ X := by omega
  obtain ⟨m1, m2⟩ := L0_mod X z n a hn hΔ
  rw [cong_iff L n _ hm (nmod_ne X n hn hΔ)]
  unfold dz
  rw [← m1, ← m2]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (cop_ΔW X z)).symm

open Classical in
/-- Regrouping the coefficient sums by the class of `L` modulo `W`. -/
theorem main_regroup (X z n : ℕ) (hn : Odd n) (hΔ : 1 ≤ Δ X) (hY : 0 < Y X) :
    ∑ r' ∈ range (Ws z), ∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), aN X z n r' L / L =
      cz z ^ 2 * ∑ ab ∈ (range (Ws z) ×ˢ range (Ws z)).filter
          (fun ab => ∀ p ∈ primesIn 3 z, goodN n p (ab.1 % p) (ab.2 % p)),
        ∑ L ∈ (Lwin (Y X)).filter (fun L => L % dz X z = L0 X z n ab.1 % dz X z),
          lam (2 * L - 1) / L := by
  set NL := ⌊7.1 * Y X⌋₊ + 1
  have Wpos := Ws_pos z
  -- both sides as sums over (r', L, a) of an indicator
  set ind : ℕ → ℕ → ℕ → ℝ := fun a r' L =>
    if (∀ p ∈ primesIn 3 z, goodN n p (a % p) (r' % p)) ∧ 7 * Y X ≤ L ∧
      L % dz X z = L0 X z n a % dz X z then lam (2 * L - 1) / L else 0 with hind
  have term : ∀ r' ∈ range (Ws z), ∀ L ∈ range NL, aN X z n r' L / L =
      ∑ a ∈ range (Ws z), cz z ^ 2 * ind a r' L := by
    intro r' _ L hL
    have Lle : (L : ℝ) ≤ 7.1 * Y X := by
      have h1 : L ≤ ⌊7.1 * Y X⌋₊ := by have := mem_range.mp hL; omega
      exact (Nat.le_floor_iff (by positivity)).mp h1
    rw [← mul_sum, sum_eq_single (L % Ws z)]
    · simp only [hind]
      unfold aN
      have gl : ∀ p ∈ primesIn 3 z, (L % Ws z) % p = L % p := fun p hp =>
        Nat.mod_mod_of_dvd L (dvd_prod_of_mem _ hp)
      have ci := class_iff X z n (L % Ws z) L hn hΔ
      rw [Nat.mod_mod] at ci
      by_cases c1 : 7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X ∧ (L + n) % (2 * Δ X) = 0 ∧
          ∀ p ∈ primesIn 3 z, goodN n p (L % p) (r' % p)
      · rw [if_pos c1, if_pos ⟨fun p hp => by rw [gl p hp]; exact c1.2.2.2 p hp, c1.1,
          ci.mpr ⟨c1.2.2.1, rfl⟩⟩]
        ring
      · rw [if_neg c1, if_neg]
        · simp
        · rintro ⟨g, h7, hc⟩
          exact c1 ⟨h7, Lle, (ci.mp hc).1, fun p hp => by rw [← gl p hp]; exact g p hp⟩
    · intro a ha hne
      simp only [hind]
      split_ifs with hc
      · exfalso
        have := ((class_iff X z n a L hn hΔ).mp hc.2.2).2
        rw [Nat.mod_eq_of_lt (mem_range.mp ha)] at this
        exact hne this.symm
      · ring
    · intro h; exact absurd (mem_range.mpr (Nat.mod_lt L Wpos)) h
  rw [sum_congr rfl fun r' hr => sum_congr rfl (term r' hr)]
  simp_rw [← mul_sum]
  congr 1
  have lhs : ∑ r' ∈ range (Ws z), ∑ L ∈ range NL, ∑ a ∈ range (Ws z), ind a r' L =
      ∑ a ∈ range (Ws z), ∑ r' ∈ range (Ws z), ∑ L ∈ range NL, ind a r' L := by
    calc _ = ∑ r' ∈ range (Ws z), ∑ a ∈ range (Ws z), ∑ L ∈ range NL, ind a r' L :=
          sum_congr rfl fun r' _ => sum_comm
      _ = _ := sum_comm
  rw [lhs, sum_filter, sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun r' _ => ?_
  unfold Lwin
  rw [filter_filter, sum_filter]
  split_ifs with hg
  · refine sum_congr rfl fun L _ => ?_
    simp only [hind]
    by_cases c : 7 * Y X ≤ L ∧ L % dz X z = L0 X z n a % dz X z
    · rw [if_pos c, if_pos ⟨hg, c⟩]
    · rw [if_neg c, if_neg (fun h => c h.2)]
  · refine sum_eq_zero fun L _ => ?_
    simp only [hind]
    rw [if_neg (fun h => hg h.1)]

end Review.Almost

namespace Review.Almost

theorem L0_odd (X z n a : ℕ) (hn : Odd n) (hΔ : 1 ≤ Δ X) : Odd (L0 X z n a) := by
  have m1 := (L0_mod X z n a hn hΔ).1
  have d2 : 2 ∣ 2 * Δ X := dvd_mul_right 2 _
  have c1 : n % (2 * Δ X) % 2 = 1 := by rw [Nat.mod_mod_of_dvd n d2]; exact Nat.odd_iff.mp hn
  have c2 : L0 X z n a % 2 = L0 X z n a % (2 * Δ X) % 2 := (Nat.mod_mod_of_dvd _ d2).symm
  have lt := Nat.mod_lt n (show 0 < 2 * Δ X by omega)
  rw [Nat.odd_iff]
  omega

open Classical in
/-- With harmonic class sums at least `0.007/phi(d)`, the coefficient sums are
at least `0.007 c_z^2 prod_p K_p(n) / phi(d)`. -/
theorem main_lower (X z n : ℕ) (hn : Odd n) (hΔ : 1 ≤ Δ X) (hY : 0 < Y X)
    (harm : ∀ L1 : ℕ, 1 ≤ L1 → Nat.Coprime (2 * L1 - 1) (2 * dz X z) →
      0.007 / (dz X z).totient ≤
        ∑ L ∈ (Lwin (Y X)).filter (fun L => L % dz X z = L1 % dz X z), lam (2 * L - 1) / L) :
    0.007 * cz z ^ 2 * (∏ p ∈ primesIn 3 z, Kn n p : ℕ) / (dz X z).totient ≤
      ∑ r' ∈ range (Ws z), ∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), aN X z n r' L / L := by
  rw [main_regroup X z n hn hΔ hY]
  set G := (range (Ws z) ×ˢ range (Ws z)).filter
    (fun ab => ∀ p ∈ primesIn 3 z, goodN n p (ab.1 % p) (ab.2 % p))
  have card : G.card = ∏ p ∈ primesIn 3 z, Kn n p :=
    crt_count (primesIn 3 z) (fun p hp => primesIn_prime hp) (fun p a b => goodN n p a b)
  have each : ∀ ab ∈ G, 0.007 / ((dz X z).totient : ℝ) ≤
      ∑ L ∈ (Lwin (Y X)).filter (fun L => L % dz X z = L0 X z n ab.1 % dz X z),
        lam (2 * L - 1) / L := by
    intro ab hab
    obtain ⟨hab0, hg⟩ := mem_filter.mp hab
    have aW : ab.1 < Ws z := mem_range.mp (mem_product.mp hab0).1
    have odd := L0_odd X z n ab.1 hn hΔ
    have L1 : 1 ≤ L0 X z n ab.1 := odd.pos
    apply harm _ L1
    -- 2 L0 - 1 is odd and prime to every p <= z
    have o2 : Odd (2 * L0 X z n ab.1 - 1) := by
      rw [Nat.odd_iff]; omega
    have cW : Nat.Coprime (2 * L0 X z n ab.1 - 1) (Ws z) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have pp := primesIn_prime hp
      rw [Nat.coprime_comm, pp.coprime_iff_not_dvd]
      intro hd
      apply (hg p hp).2.1
      have m2 := (L0_mod X z n ab.1 hn hΔ).2
      have pW : p ∣ Ws z := dvd_prod_of_mem _ hp
      have hm : L0 X z n ab.1 % p = ab.1 % p := by
        rw [← Nat.mod_mod_of_dvd _ pW, m2, Nat.mod_mod_of_dvd _ pW]
      have : (L0 X z n ab.1 : ZMod p) = ((ab.1 % p : ℕ) : ZMod p) := by
        rw [← hm, ZMod.natCast_mod]
      rw [← this]
      have e : ((2 * L0 X z n ab.1 - 1 : ℕ) : ZMod p) = 2 * (L0 X z n ab.1 : ZMod p) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← e]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have c2 : Nat.Coprime (2 * L0 X z n ab.1 - 1) (2 * (2 * Δ X)) := by
      obtain ⟨c, hc⟩ : ∃ c, Δ X = 2 ^ c := ⟨_, rfl⟩
      rw [hc, ← pow_succ', ← pow_succ']
      exact (Nat.coprime_two_right.mpr o2).pow_right _
    unfold dz
    rw [← mul_assoc]
    exact Nat.Coprime.mul_right c2 cW
  have hsum := sum_le_sum each
  rw [sum_const, card, nsmul_eq_mul] at hsum
  have cz0 : 0 ≤ cz z ^ 2 := sq_nonneg _
  calc 0.007 * cz z ^ 2 * (∏ p ∈ primesIn 3 z, Kn n p : ℕ) / (dz X z).totient =
        cz z ^ 2 * ((∏ p ∈ primesIn 3 z, Kn n p : ℕ) * (0.007 / (dz X z).totient)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum cz0

end Review.Almost

namespace Review.Almost

open Classical in
/-- The summed main terms are at least `0.028 I M prod_p f_p(n)`. -/
theorem main_value (X z n : ℕ) (φ : ℝ → ℝ) (t : ℝ) (hz : 2 ≤ z) (hn : Odd n) (hΔ : 1 ≤ Δ X)
    (hXp : (0 : ℝ) < X) (hX : (X : ℝ) ≤ t)
    (harm : ∀ L1 : ℕ, 1 ≤ L1 → Nat.Coprime (2 * L1 - 1) (2 * dz X z) →
      0.007 / (dz X z).totient ≤
        ∑ L ∈ (Lwin (Y X)).filter (fun L => L % dz X z = L1 % dz X z), lam (2 * L - 1) / L)
    (hI : 0 ≤ ∫ s, φ s * exp (s / Q X)) :
    0.028 * (∫ s, φ s * exp (s / Q X)) * M X * ∏ p ∈ primesIn 3 z, fK n p ≤
      ∑ r' ∈ range (Ws z), Mkern φ X (dz X z) (aN X z n r') t := by
  set I := ∫ s, φ s * exp (s / Q X)
  have hY := Y_pos X
  have hQ : 0 < Q X := by unfold Q; positivity
  have dpos : 0 < dz X z := by
    unfold dz; have := Ws_pos z; positivity
  have hφ : (0 : ℝ) < (dz X z).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr dpos)
  have hD : (0 : ℝ) < Δ X := by exact_mod_cast hΔ
  have key := density_identity X z n hz hΔ
  have ml := main_lower X z n hn hΔ hY harm
  set S := ∑ r' ∈ range (Ws z), ∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), aN X z n r' L / L
  set P := ((∏ p ∈ primesIn 3 z, Kn n p : ℕ) : ℝ)
  set Fp := ∏ p ∈ primesIn 3 z, fK n p
  have F0 : 0 ≤ Fp := prod_nonneg fun p _ => fK_nonneg n p
  have tQ : Y X ≤ t / Q X := by
    unfold Q; rw [div_div_eq_mul_div, le_div_iff₀ hXp]; nlinarith
  have c0 : 0 ≤ t / (Q X * (dz X z).totient) := by
    have : 0 ≤ t := by linarith
    positivity
  calc 0.028 * I * M X * Fp = 0.007 * I * Y X * (4 * Fp / (Δ X : ℝ) ^ 2) := by unfold M; ring
    _ ≤ 0.007 * I * (t / Q X) * (4 * Fp / (Δ X : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left tQ (by positivity)
    _ = 0.007 * I * (t / Q X) * (cz z ^ 2 * P / ((dz X z).totient : ℝ) ^ 2) := by rw [key]
    _ = t / (Q X * (dz X z).totient) *
          (0.007 * cz z ^ 2 * P / (dz X z).totient) * I := by
      field_simp
    _ ≤ t / (Q X * (dz X z).totient) * S * I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ml c0) hI
    _ = ∑ r' ∈ range (Ws z), Mkern φ X (dz X z) (aN X z n r') t := by
      simp only [Mkern, S]; rw [← sum_mul, ← mul_sum]

end Review.Almost
