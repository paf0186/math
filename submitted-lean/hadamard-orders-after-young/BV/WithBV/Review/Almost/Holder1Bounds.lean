/- Source: claude-young-review, Review/Almost/Holder1Bounds.lean. -/
import WithBV.Review.Almost.Holder1Sum
import WithBV.Review.Almost.QPairAux
import WithBV.Review.GBounds
import WithBV.Review.Published

/-!
# Bounds for the pieces of the first Holder integral

* `Bh_le`: `B_g << G(g)^2 Y/(g Delta)` for odd `g` (divisor second moment).
* `Acl_even`: `A_g(c) = 0` for even `g`, since every `L` is odd.
* `Acl_sum_le`: `sum_c A_g(c) << log Y (8Y)^eps Y / g`, used for large `g`.
* `Acl_small`: `A_g(c) << Y G(g)^e / (Delta g)` for `g <= Y^(1/10)`, from
  Young's Lemma 5.2.
-/

open Finset Real Filter

namespace Review.Almost

open Review.Elementary

theorem G_two_pow (c : ℕ) : G (2 ^ c) ≤ 3 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [G]
  · rw [← G_two]
    apply G_mono
    rw [Nat.primeFactors_prime_pow hc.ne' Nat.prime_two, Nat.prime_two.primeFactors]

theorem G_Δ (X : ℕ) : G (Δ X) ≤ 3 := G_two_pow _

open Classical in
theorem Bh_le (X g : ℕ) (hg : Odd g) :
    Bh X g ≤ 18 * exp 24 * G g ^ 2 * (0.1 * Y X / (Δ X * g)) := by
  set D := g * Δ X
  have gpos := hg.pos
  have Dpos : 0 < D := Nat.mul_pos gpos (Δ_pos X)
  have DR : (0 : ℝ) < D := by exact_mod_cast Dpos
  set K := ⌊0.1 * Y X / D⌋₊
  have cop : Nat.Coprime g (Δ X) := by
    obtain ⟨c, hc⟩ : ∃ c, Δ X = 2 ^ c := ⟨_, rfl⟩
    rw [hc]; exact (Nat.coprime_two_right.mpr hg).pow_right c
  have dvdD : ∀ h : ℤ, (g : ℤ) ∣ h → ((Δ X : ℕ) : ℤ) ∣ h → (D : ℤ) ∣ h := by
    intro h a b
    push_cast [D]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact cop)).mul_dvd a b
  set S1 := (Ioc 0 K).image (fun k : ℕ => ((D * k : ℕ) : ℤ))
  set S2 := (Ioc 0 K).image (fun k : ℕ => -((D * k : ℕ) : ℤ))
  have sub : (Hsm X).filter (fun h => (g : ℤ) ∣ h ∧ ((Δ X : ℕ) : ℤ) ∣ h) ⊆ S1 ∪ S2 := by
    intro h hh
    obtain ⟨hH, ⟨dg, dΔ⟩⟩ := mem_filter.mp hh
    obtain ⟨-, hne, hsz⟩ := mem_filter.mp hH
    obtain ⟨k, hk⟩ := dvdD h dg dΔ
    have kne : k ≠ 0 := by rintro rfl; simp at hk; exact hne hk
    have kle : k.natAbs ≤ K := by
      apply Nat.le_floor
      rw [le_div_iff₀ DR]
      have : |(h : ℝ)| = D * k.natAbs := by
        rw [hk]; push_cast; rw [abs_mul, abs_of_nonneg (by positivity)]
        simp [Nat.cast_natAbs, Int.cast_abs]
      rw [this] at hsz; linarith
    have kpos : 0 < k.natAbs := Int.natAbs_pos.mpr kne
    rcases lt_or_gt_of_ne kne with kn | kp
    · refine mem_union_right _ (mem_image.mpr ⟨k.natAbs, mem_Ioc.mpr ⟨kpos, kle⟩, ?_⟩)
      rw [hk, Nat.cast_mul, Int.ofNat_natAbs_of_nonpos kn.le]; ring
    · refine mem_union_left _ (mem_image.mpr ⟨k.natAbs, mem_Ioc.mpr ⟨kpos, kle⟩, ?_⟩)
      rw [hk, Nat.cast_mul, Int.natAbs_of_nonneg kp.le]
  have inj1 : Set.InjOn (fun k : ℕ => ((D * k : ℕ) : ℤ)) (Ioc 0 K) := by
    intro a _ b _ e; simp only [Nat.cast_mul] at e
    have := Int.eq_of_mul_eq_mul_left (by exact_mod_cast Dpos.ne') e
    exact_mod_cast this
  have inj2 : Set.InjOn (fun k : ℕ => -((D * k : ℕ) : ℤ)) (Ioc 0 K) := by
    intro a _ b _ e; simp only [neg_inj, Nat.cast_mul] at e
    have := Int.eq_of_mul_eq_mul_left (by exact_mod_cast Dpos.ne') e
    exact_mod_cast this
  have each : ∀ k ∈ Ioc 0 K, G (D * k) ^ 2 ≤ 9 * G g ^ 2 * G k ^ 2 := by
    intro k hk
    have kpos := (mem_Ioc.mp hk).1
    have : G (D * k) ≤ 3 * G g * G k := by
      calc G (D * k) ≤ G D * G k := G_mul_le Dpos.ne' kpos.ne'
        _ ≤ (G g * G (Δ X)) * G k := by
            gcongr
            · exact G_nonneg' _
            · exact G_mul_le gpos.ne' (Δ_pos X).ne'
        _ ≤ (G g * 3) * G k := by
            gcongr
            · exact G_nonneg' _
            · exact G_nonneg' _
            · exact G_Δ X
        _ = 3 * G g * G k := by ring
    have := pow_le_pow_left₀ (G_nonneg' _) this 2
    nlinarith
  have half : ∑ k ∈ Ioc 0 K, G (D * k) ^ 2 ≤ 9 * G g ^ 2 * (exp 24 * K) := by
    calc ∑ k ∈ Ioc 0 K, G (D * k) ^ 2 ≤ ∑ k ∈ Ioc 0 K, 9 * G g ^ 2 * G k ^ 2 := sum_le_sum each
      _ = 9 * G g ^ 2 * ∑ k ∈ Ioc 0 K, G k ^ 2 := by rw [mul_sum]
      _ ≤ 9 * G g ^ 2 * (exp 24 * K) :=
          mul_le_mul_of_nonneg_left (Review.GBounds.sum_G_sq_le K) (by positivity)
  have Kle : (K : ℝ) ≤ 0.1 * Y X / D := Nat.floor_le (by have := Y_pos X; positivity)
  unfold Bh
  rw [← sum_filter]
  calc ∑ h ∈ (Hsm X).filter (fun h => (g : ℤ) ∣ h ∧ ((Δ X : ℕ) : ℤ) ∣ h), G h.natAbs ^ 2
      ≤ ∑ h ∈ S1 ∪ S2, G h.natAbs ^ 2 :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
    _ ≤ ∑ h ∈ S1, G h.natAbs ^ 2 + ∑ h ∈ S2, G h.natAbs ^ 2 := by
        rw [← sum_union_inter]
        have : 0 ≤ ∑ h ∈ S1 ∩ S2, G h.natAbs ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        linarith
    _ = ∑ k ∈ Ioc 0 K, G (D * k) ^ 2 + ∑ k ∈ Ioc 0 K, G (D * k) ^ 2 := by
        rw [sum_image inj1, sum_image inj2]
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
    _ ≤ 2 * (9 * G g ^ 2 * (exp 24 * (0.1 * Y X / D))) := by
        have := mul_le_mul_of_nonneg_left Kle (show 0 ≤ 9 * G g ^ 2 * exp 24 by positivity)
        nlinarith
    _ = 18 * exp 24 * G g ^ 2 * (0.1 * Y X / (Δ X * g)) := by
        simp only [D]; push_cast; ring

theorem fG_odd {X g L : ℕ} (hg : Even g) (hL : L ∈ Lset X) : fG g L = 0 := by
  unfold fG
  rw [if_neg]
  intro d
  classical
  exact (Nat.not_even_iff_odd.mpr (mem_filter.mp hL).2.2.2) (hg.trans_dvd d)

theorem Acl_even {X g : ℕ} (hg : Even g) (c : ℕ) : Acl X g c = 0 := by
  classical
  unfold Acl
  exact sum_eq_zero fun L hL => fG_odd hg (mem_filter.mp hL).1

theorem sum_Acl (X g : ℕ) : ∑ c ∈ range (2 * Δ X), Acl X g c = ∑ L ∈ Lset X, fG g L := by
  classical
  unfold Acl
  have hn : 0 < 2 * Δ X := by have := Δ_pos X; omega
  exact sum_fiberwise_of_maps_to (fun L _ => mem_range.mpr (Nat.mod_lt L hn)) (fG g)

theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  rw [sq (∑ i ∈ s, a i), sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum ha hi) (ha i hi)

theorem Acl_nonneg (X g c : ℕ) : 0 ≤ Acl X g c := by
  classical
  unfold Acl; exact sum_nonneg fun L _ => fG_nonneg g L

/-- The number of `L` in range divisible by `g` is at most `7.1 Y / g`. -/
theorem card_mult (X g : ℕ) (hg : 0 < g) :
    (((Lset X).filter (fun L => g ∣ L)).card : ℝ) ≤ 7.1 * Y X / g := by
  classical
  have gR : (0 : ℝ) < g := by exact_mod_cast hg
  set T := ⌊7.1 * Y X / g⌋₊
  have inj : Set.InjOn (fun L => L / g) ((Lset X).filter (fun L => g ∣ L)) := by
    intro a ha b hb e
    simp only at e
    rw [← Nat.div_mul_cancel (mem_filter.mp ha).2, ← Nat.div_mul_cancel (mem_filter.mp hb).2, e]
  have maps : ∀ L ∈ (Lset X).filter (fun L => g ∣ L), L / g ∈ Icc 1 T := by
    intro L hL
    obtain ⟨hLs, d⟩ := mem_filter.mp hL
    have Lp := Lset_pos hLs
    have L2 : (L : ℝ) ≤ 7.1 * Y X := (mem_filter.mp hLs).2.2.1
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd Lp d) hg, Nat.le_floor ?_⟩
    rw [le_div_iff₀ gR]
    have : ((L / g : ℕ) : ℝ) * g = L := by exact_mod_cast Nat.div_mul_cancel d
    linarith
  have := card_le_card_of_injOn _ maps inj
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact le_trans (by exact_mod_cast this) (Nat.floor_le (by have := Y_pos X; positivity))

/-- Large `g`: `sum_c A_g(c)^2 <= (log(15Y) C (8Y)^eps 7.1Y/g)^2`. -/
theorem Acl_large (X g : ℕ) (hg : 0 < g) (C ε : ℝ) (hε : 0 < ε)
    (hC : ∀ k : ℕ, 1 ≤ k → G k ^ 2 ≤ C * (k : ℝ) ^ ε) (hY : 1 ≤ Y X) :
    ∑ c ∈ range (2 * Δ X), Acl X g c ^ 2 ≤
      (log (15 * Y X) * (C * (8 * Y X) ^ ε) * (7.1 * Y X / g)) ^ 2 := by
  classical
  refine (sum_sq_le_sq_sum _ _ fun c _ => Acl_nonneg X g c).trans ?_
  rw [sum_Acl]
  have C0 : 0 ≤ C := by
    have h1 := hC 1 le_rfl
    rw [Nat.cast_one, one_rpow, mul_one] at h1
    nlinarith [sq_nonneg (G 1)]
  have bound : ∀ L ∈ Lset X, fG g L ≤ (if g ∣ L then log (15 * Y X) * (C * (8 * Y X) ^ ε) else 0) := by
    intro L hL
    unfold fG
    split_ifs with d
    · have L1 : 1 ≤ L := Lset_pos hL
      have L2 : (L : ℝ) ≤ 7.1 * Y X := (mem_filter.mp hL).2.2.1
      have b1 : bL L ≤ log (15 * Y X) := by
        unfold bL
        calc lam (2 * L - 1) ≤ log ((2 * L - 1 : ℕ) : ℝ) := lam_le
          _ ≤ log (15 * Y X) := by
              rcases Nat.eq_zero_or_pos (2 * L - 1) with h0 | h0
              · rw [h0]; simp; exact log_nonneg (by linarith)
              · apply log_le_log (by exact_mod_cast h0)
                have : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * L := by
                  rw [Nat.cast_sub (by omega)]; push_cast; linarith
                linarith
      have b2 : G L ^ 2 ≤ C * (8 * Y X) ^ ε := by
        refine (hC L L1).trans (mul_le_mul_of_nonneg_left ?_ C0)
        exact rpow_le_rpow (by positivity) (by linarith) hε.le
      exact mul_le_mul b1 b2 (sq_nonneg _) (log_nonneg (by linarith))
    · rfl
  have s1 : ∑ L ∈ Lset X, fG g L ≤ log (15 * Y X) * (C * (8 * Y X) ^ ε) *
      ((Lset X).filter (fun L => g ∣ L)).card := by
    refine (sum_le_sum bound).trans (le_of_eq ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have s0 : 0 ≤ ∑ L ∈ Lset X, fG g L := sum_nonneg fun L _ => fG_nonneg g L
  have pos : 0 ≤ log (15 * Y X) * (C * (8 * Y X) ^ ε) := by
    have := log_nonneg (show (1 : ℝ) ≤ 15 * Y X by linarith)
    positivity
  apply pow_le_pow_left₀ s0
  exact s1.trans (mul_le_mul_of_nonneg_left (card_mult X g hg) pos)

open Classical in
/-- Small odd `g`: `A_g(c) <= K Y G(g)^e / (Delta g)`, from Young's Lemma 5.2
with the form `2L - 1`, modulus `2 Delta g` and `J = 2`. -/
theorem Acl_small (y52 : Review.Published.YoungLemma52One) : ∃ K > (0 : ℝ), ∃ e : ℕ,
    ∀ X g c : ℕ, Odd g → 15 ≤ Y X → ((2 * Δ X * g : ℕ) : ℝ) ≤ Y X ^ (1 / 5 : ℝ) →
      Acl X g c ≤ K * Y X * G g ^ e / (Δ X * g) := by
  obtain ⟨K, hK, e, h52⟩ := y52 8 13 (by norm_num) (by norm_num) 2
  refine ⟨3 ^ (e + 1) * K, by positivity, e, fun X g c hg hY hm => ?_⟩
  set Yv := Y X
  set m := 2 * Δ X * g
  have gpos := hg.pos
  have mpos : 1 ≤ m := Nat.mul_pos (Nat.mul_pos (by norm_num) (Δ_pos X)) gpos
  set T := (Lset X).filter (fun L => L % (2 * Δ X) = c ∧ g ∣ L ∧ (2 * L - 1).Prime)
  have lY : 0 < log Yv := log_pos (by linarith)
  have l15 : log (15 * Yv) ≤ 2 * log Yv := by
    rw [log_mul (by norm_num) (by linarith)]
    have : log (15 : ℝ) ≤ log Yv := log_le_log (by norm_num) hY
    linarith
  -- step 1: A_g(c) <= log(15Y) sum_{L in T} G(L)^2
  have step1 : Acl X g c ≤ log (15 * Yv) * ∑ L ∈ T, G L ^ 2 := by
    set A := (Lset X).filter (fun L => L % (2 * Δ X) = c)
    have hT : T = A.filter (fun L => g ∣ L ∧ (2 * L - 1).Prime) := by
      simp only [T, A, filter_filter]
    calc Acl X g c = ∑ L ∈ A, fG g L := rfl
      _ ≤ ∑ L ∈ A, (if g ∣ L ∧ (2 * L - 1).Prime then log (15 * Yv) * G L ^ 2 else 0) := by
          refine sum_le_sum fun L hL => ?_
          obtain ⟨hLs, -⟩ := mem_filter.mp hL
          have L2 : (L : ℝ) ≤ 7.1 * Yv := (mem_filter.mp hLs).2.2.1
          unfold fG bL
          by_cases d : g ∣ L
          · by_cases pr : (2 * L - 1).Prime
            · rw [if_pos d, if_pos ⟨d, pr⟩]
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              unfold lam; rw [if_pos pr]
              apply log_le_log (by exact_mod_cast pr.pos)
              have : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * L := by
                rw [Nat.cast_sub (by have := pr.pos; omega)]; push_cast; linarith
              linarith
            · rw [if_pos d, if_neg (fun h => pr h.2)]
              unfold lam; rw [if_neg pr]; simp
          · rw [if_neg d, if_neg (fun h => d h.1)]
      _ = log (15 * Yv) * ∑ L ∈ T, G L ^ 2 := by rw [hT, mul_sum]; exact (sum_filter _ _).symm
  -- step 2: Lemma 5.2
  rcases T.eq_empty_or_nonempty with hT | ⟨L0, hL0⟩
  · rw [hT, sum_empty, mul_zero] at step1
    refine step1.trans ?_
    have := one_le_G g; positivity
  obtain ⟨hL0s, hc0, dg0, -⟩ := mem_filter.mp hL0
  set S52 := (Icc ⌈-(8 * Yv)⌉ ⌊8 * Yv⌋).filter (fun x : ℤ => x ≡ (L0 : ℤ) [ZMOD m] ∧ x ≠ 0 ∧
    ((2 : ℤ) * x + -1).natAbs.Prime ∧ 13 * Yv ≤ ((2 : ℤ) : ℝ) * (x : ℝ) + ((-1 : ℤ) : ℝ))
  have cop : Nat.Coprime (2 * Δ X) g := by
    obtain ⟨c', hc'⟩ : ∃ c', Δ X = 2 ^ c' := ⟨_, rfl⟩
    rw [hc', ← pow_succ']
    exact (Nat.coprime_two_left.mpr hg).pow_left _
  have inj : Set.InjOn (fun L : ℕ => (L : ℤ)) T := fun a _ b _ e => by
    simp only at e; exact_mod_cast e
  have sub : T.image (fun L : ℕ => (L : ℤ)) ⊆ S52 := by
    intro x hx
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hx
    obtain ⟨hLs, hc, dg, pr⟩ := mem_filter.mp hL
    have L2 : (L : ℝ) ≤ 7.1 * Yv := (mem_filter.mp hLs).2.2.1
    have L1 : (7 : ℝ) * Yv ≤ L := (mem_filter.mp hLs).2.1
    have Lp := Lset_pos hLs
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · apply Int.ceil_le.mpr; push_cast; linarith
    · apply Int.le_floor.mpr; push_cast; linarith
    · apply Int.natCast_modEq_iff.mpr
      have m1 : L ≡ L0 [MOD 2 * Δ X] := by unfold Nat.ModEq; rw [hc, hc0]
      have m2 : L ≡ L0 [MOD g] := by
        unfold Nat.ModEq; rw [Nat.mod_eq_zero_of_dvd dg, Nat.mod_eq_zero_of_dvd dg0]
      exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨m1, m2⟩
    · exact_mod_cast Lp.ne'
    · have : ((2 : ℤ) * (L : ℤ) + -1) = ((2 * L - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this, Int.natAbs_natCast]; exact pr
    · push_cast; linarith
  have bound := h52 Yv (by linarith) 2 (-1) (by norm_num) m mpos hm (L0 : ℤ) 0
    (by simp; have := Y_pos X; positivity)
  have sumT : ∑ L ∈ T, G L ^ 2 ≤ ∑ x ∈ S52, G (x - 0).natAbs ^ 2 := by
    calc ∑ L ∈ T, G L ^ 2 = ∑ x ∈ T.image (fun L : ℕ => (L : ℤ)), G (x - 0).natAbs ^ 2 := by
          rw [sum_image inj]; simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  have Gm : G m ≤ 3 * G g := by
    obtain ⟨c', hc'⟩ : ∃ c', Δ X = 2 ^ c' := ⟨_, rfl⟩
    have h2 : 2 * Δ X = 2 ^ (c' + 1) := by rw [hc', pow_succ']
    calc G m ≤ G (2 * Δ X) * G g := G_mul_le (by have := Δ_pos X; omega) gpos.ne'
      _ ≤ 3 * G g := by
          rw [h2]; exact mul_le_mul_of_nonneg_right (G_two_pow _) (G_nonneg' _)
  have G2 : G (2 : ℤ).natAbs = 3 := G_two
  rw [G2] at bound
  have mR : (m : ℝ) = 2 * Δ X * g := by simp [m]
  have Gme : G m ^ e ≤ (3 * G g) ^ e := pow_le_pow_left₀ (G_nonneg' _) Gm e
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  have gR : (0 : ℝ) < g := by exact_mod_cast gpos
  calc Acl X g c ≤ log (15 * Yv) * ∑ L ∈ T, G L ^ 2 := step1
    _ ≤ (2 * log Yv) * (K * (Yv / (m * log Yv)) * 3 * G m ^ e) := by
        apply mul_le_mul l15 (sumT.trans bound) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ ≤ (2 * log Yv) * (K * (Yv / (m * log Yv)) * 3 * (3 * G g) ^ e) := by gcongr
    _ = 3 ^ (e + 1) * K * Yv * G g ^ e / (Δ X * g) := by
        rw [mR, mul_pow, pow_succ]; field_simp

end Review.Almost
