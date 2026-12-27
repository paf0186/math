/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.PrimePairs

open Finset ReviewSieve ReviewB2
namespace ReviewSecond

lemma pairSet_mem {Y : ℝ} {z : ℕ × ℕ} (hz : z ∈ ReviewMoments.pairSet Y) :
    (⌈Y⌉₊ ≤ z.1 ∧ z.1 ≤ ⌊2 * Y⌋₊ ∧ ⌈2 * Y⌉₊ ≤ z.2 ∧ z.2 ≤ ⌊3 * Y⌋₊) ∧ Odd z.1 ∧ Odd z.2 ∧
      (2 * z.1 - 1).Prime ∧ (2 * z.2 - 1).Prime ∧ (2 * (z.1 + 2 * z.2) - 1).Prime := by
  simp only [ReviewMoments.pairSet, mem_filter, mem_product, mem_Icc] at hz
  exact ⟨⟨hz.1.1.1, hz.1.1.2, hz.1.2.1, hz.1.2.2⟩, hz.2⟩

open Young in
/-- Collisions are counted by quadruples of pairs and the large prime of the first triple. -/
lemma coll_le (Z Y : ℝ) (l : ℕ) :
    (collisions (ReviewMoments.tripleSet Z Y l)).card ≤
      ∑ zz ∈ ((ReviewMoments.pairSet Y) ×ˢ (ReviewMoments.pairSet Y)).filter
          (fun zz => zz.1.2 ≠ zz.2.2),
        (Npair (Z / Y) l zz.1.1 zz.1.2 zz.2.1 zz.2.2).card := by
  classical
  set T := ReviewMoments.tripleSet Z Y l
  set D := ((ReviewMoments.pairSet Y) ×ˢ (ReviewMoments.pairSet Y)).filter
    (fun zz : (ℕ × ℕ) × (ℕ × ℕ) => zz.1.2 ≠ zz.2.2)
  have hmem : ∀ t ∈ T, (t.u, t.v) ∈ ReviewMoments.pairSet Y ∧
      t.q ∈ ReviewMoments.progPrimes (Z / Y) (2 ^ (l + 1)) (ReviewMoments.resid l t.u t.v) := by
    intro t ht
    simp only [T, ReviewMoments.tripleSet, mem_biUnion, mem_image] at ht
    obtain ⟨z, hz, q, hq, rfl⟩ := ht
    exact ⟨hz, hq⟩
  set f : Triple × Triple → (ℕ × ℕ) × (ℕ × ℕ) := fun p => ((p.1.u, p.1.v), (p.2.u, p.2.v))
  have hmaps : ∀ p ∈ collisions T, f p ∈ D := by
    intro p hp
    simp only [collisions, mem_filter, mem_product] at hp
    simp only [D, f, mem_filter, mem_product]
    exact ⟨⟨(hmem _ hp.1.1).1, (hmem _ hp.1.2).1⟩, hp.2.2⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_le_sum
  intro zz _
  apply card_le_card_of_injOn (fun p => p.1.q)
  · intro p hp
    obtain ⟨hpc, hpf⟩ := mem_filter.mp hp
    simp only [collisions, mem_filter, mem_product] at hpc
    obtain ⟨⟨h1, h2⟩, hval, -⟩ := hpc
    subst hpf
    simp only [Finset.mem_coe, Npair, mem_filter, f]
    refine ⟨(hmem _ h1).2, p.2.q, mem_filter.mpr ⟨(hmem _ h2).2, ?_⟩⟩
    simpa [Triple.value, Triple.L] using hval
  · intro p hp p' hp' heq
    simp only at heq
    obtain ⟨hpc, hpf⟩ := mem_filter.mp hp
    obtain ⟨hpc', hpf'⟩ := mem_filter.mp hp'
    simp only [collisions, mem_filter, mem_product] at hpc hpc'
    have e := hpf.trans hpf'.symm
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨⟨eu, ev⟩, eu', ev'⟩ := e
    have hv1 := hpc.2.1
    have hv2 := hpc'.2.1
    simp only [Triple.value, Triple.L] at hv1 hv2
    rw [eu, ev, heq] at hv1
    rw [eu', ev'] at hv1
    have hL : 0 < p'.2.u + 2 * p'.2.v := by
      have := (pairSet_mem (hmem _ hpc'.1.2).1).2.1; have := this.pos; omega
    have hq : p.2.q = p'.2.q := by
      have : p.2.q * (p'.2.u + 2 * p'.2.v) = p'.2.q * (p'.2.u + 2 * p'.2.v) := by omega
      exact Nat.eq_of_mul_eq_mul_right hL this
    obtain ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩ := p
    obtain ⟨⟨a1', b1', c1'⟩, ⟨a2', b2', c2'⟩⟩ := p'
    simp only at eu ev eu' ev' heq hq
    subst eu ev eu' ev' heq hq
    rfl

open Young in
lemma T_card_le (Z Y : ℝ) (l : ℕ) :
    (ReviewMoments.tripleSet Z Y l).card ≤
      (ReviewMoments.pairSet Y).card * (⌊2 * (Z / Y)⌋₊ - ⌊Z / Y⌋₊) := by
  unfold ReviewMoments.tripleSet
  refine (card_biUnion_le).trans ?_
  refine (sum_le_sum (g := fun _ => ⌊2 * (Z / Y)⌋₊ - ⌊Z / Y⌋₊) ?_).trans (by rw [sum_const, smul_eq_mul])
  intro z _
  refine card_image_le.trans ?_
  unfold ReviewMoments.progPrimes
  refine (card_filter_le _ _).trans ?_
  simp


lemma pair_bounds {Y : ℝ} (hY : 0 ≤ Y) {z : ℕ × ℕ} (hz : z ∈ ReviewMoments.pairSet Y) :
    Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * Y ∧ 2 * Y ≤ z.2 ∧ (z.2 : ℝ) ≤ 3 * Y := by
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := pairSet_mem hz
  refine ⟨(Nat.le_ceil Y).trans (by exact_mod_cast a1), le_trans (by exact_mod_cast a2)
    (Nat.floor_le (by linarith)), (Nat.le_ceil _).trans (by exact_mod_cast a3),
    le_trans (by exact_mod_cast a4) (Nat.floor_le (by linarith))⟩

/-- Exponential scales: `Y = e^λ`, `Z = e^{λ²}`. -/
lemma scale_facts (lam Y Z : ℝ) (hlam : 10 ^ 6 ≤ lam) (hY : Y = Real.exp lam)
    (hZ : Z = Real.exp (lam ^ 2)) :
    lam ^ 2 / 2 ≤ Y ∧ Y ^ 4 ≤ Z ∧ 1 ≤ Y ∧ Real.log Y = lam ∧ Real.log Z = lam ^ 2 := by
  have h1 : lam ^ 2 / 2 ≤ Y := by
    rw [hY]; have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ lam by linarith); nlinarith
  refine ⟨h1, ?_, by nlinarith, by rw [hY, Real.log_exp], by rw [hZ, Real.log_exp]⟩
  rw [hY, hZ, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

lemma U_upper (lam Y W s n h U : ℝ) (hlam : 10 ^ 6 ≤ lam) (hYl : lam ^ 2 / 2 ≤ Y) (hY1 : 1 ≤ Y)
    (hW3 : Y ^ 3 ≤ W) (hh1 : 1 ≤ h) (hn0 : 0 < n) (hn_hi : n ≤ 4 * lam) (hs0 : 0 < s)
    (hsh : n * (5 * Y) ≤ s * h) (hU_hi : U ≤ (W + 1) / s + 1) :
    U ≤ 1.01 * W * h / (5 * n * Y) := by
  have hbig : 1 + 5 * n * Y ≤ W / 100 := by
    have h1 : 5 * n * Y ≤ 20 * lam * Y := by nlinarith
    have h2 : (2100 : ℝ) * lam ≤ Y ^ 2 := by nlinarith
    have h3 : 100 * (1 + 20 * lam * Y) ≤ Y ^ 3 := by nlinarith
    linarith
  refine hU_hi.trans ?_
  have hW0 : 0 ≤ W := by nlinarith
  have e1 : (W + 1) / s ≤ (W + 1) * h / (5 * n * Y) := by
    rw [div_le_div_iff₀ hs0 (by positivity)]
    have := mul_le_mul_of_nonneg_left hsh (show 0 ≤ W + 1 by linarith)
    calc (W + 1) * (5 * n * Y) = (W + 1) * (n * (5 * Y)) := by ring
      _ ≤ (W + 1) * (s * h) := this
      _ = _ := by ring
  have e2 : (W + 1) * h / (5 * n * Y) + 1 ≤ 1.01 * W * h / (5 * n * Y) := by
    rw [div_add_one (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    have t1 : (1 + 5 * n * Y) * h ≤ W / 100 * h := mul_le_mul_of_nonneg_right hbig (by linarith)
    have t2 : 5 * n * Y ≤ 5 * n * Y * h := le_mul_of_one_le_right (by positivity) hh1
    nlinarith
  linarith

lemma logU_lower (lam Y Z W s D U n : ℝ) (hlam : 10 ^ 6 ≤ lam) (hY1 : 1 ≤ Y) (hZ0 : 0 < Z)
    (hlogY : Real.log Y = lam) (hlogZ : Real.log Z = lam ^ 2) (hZW : Z = W * Y) (hW4 : 4 ≤ W)
    (hn_hi : n ≤ 4 * lam) (hs0 : 0 < s) (hs_hi : s ≤ n * (8 * Y)) (hD_lo : W - 1 ≤ D)
    (hU_lo : D / s ≤ U) : 0.99 * lam ^ 2 ≤ Real.log U := by
  have hlam0 : 0 < lam := by linarith
  have hU_lo2 : Z / (64 * lam * Y ^ 2) ≤ U := by
    refine le_trans ?_ hU_lo
    rw [div_le_div_iff₀ (by positivity) hs0, hZW]
    have h1 : s ≤ 32 * lam * Y := by nlinarith
    have h2 : W * Y * s ≤ W * Y * (32 * lam * Y) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (W / 2) * (64 * lam * Y ^ 2) ≤ D * (64 * lam * Y ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc W * Y * s ≤ W * Y * (32 * lam * Y) := h2
      _ = (W / 2) * (64 * lam * Y ^ 2) := by ring
      _ ≤ _ := h3
  have hpos : 0 < Z / (64 * lam * Y ^ 2) := div_pos hZ0 (by positivity)
  refine le_trans ?_ (Real.log_le_log hpos hU_lo2)
  rw [Real.log_div hZ0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, hlogY, hlogZ]
  have := Real.log_le_sub_one_of_pos (show 0 < 64 * lam by positivity)
  push_cast; nlinarith

lemma sqrtU_le (W s U : ℝ) (hW4 : 4 ≤ W) (hs1 : 1 ≤ s) (hU_hi : U ≤ (W + 1) / s + 1) :
    Real.sqrt U ≤ W - 1 := by
  have hU2 : U ≤ W + 2 := by
    refine hU_hi.trans ?_
    have : (W + 1) / s ≤ W + 1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

lemma final_ineq (lam Y Z W U h F lU : ℝ) (l : ℕ) (hlam : 10 ^ 6 ≤ lam) (hY0 : 0 < Y) (hW0 : 0 ≤ W)
    (hh0 : 0 ≤ h) (hF : 0 ≤ F) (hZW : Z = W * Y) (hU0 : 0 ≤ U)
    (hU : U ≤ 1.01 * W * h / (5 * (2 * 2 ^ l) * Y)) (hlU : 0.99 * lam ^ 2 ≤ lU) :
    73 * U * F ^ 2 / lU ^ 2 ≤ 8 * Z * h / (2 ^ l * Y ^ 2 * lam ^ 4) * F ^ 2 := by
  have hlam4 : 0 < lam ^ 4 := by positivity
  have hlog2 : 0.98 * lam ^ 4 ≤ lU ^ 2 := by nlinarith
  rw [div_le_iff₀ (by nlinarith), hZW]
  have hl0 : (0 : ℝ) < 2 ^ l := by positivity
  set A := W * h / (2 ^ l * Y)
  have hA : 0 ≤ A := by positivity
  have e1 : 1.01 * W * h / (5 * (2 * 2 ^ l) * Y) = (1.01 / 10) * A := by
    simp only [A]; field_simp; ring
  have e2 : 8 * (W * Y) * h / (2 ^ l * Y ^ 2 * lam ^ 4) * F ^ 2 = 8 * A * F ^ 2 / lam ^ 4 := by
    simp only [A]; field_simp
  rw [e1] at hU; rw [e2]
  have hF2 : 0 ≤ F ^ 2 := by positivity
  have h1 : 73 * U * F ^ 2 ≤ 73 * ((1.01 / 10) * A) * F ^ 2 := by gcongr
  have h2 : 8 * A * F ^ 2 / lam ^ 4 * (0.98 * lam ^ 4) ≤ 8 * A * F ^ 2 / lam ^ 4 * lU ^ 2 :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have h3 : 8 * A * F ^ 2 / lam ^ 4 * (0.98 * lam ^ 4) = 7.84 * A * F ^ 2 := by
    field_simp; ring
  have h4 : 73 * ((1.01 / 10) * A) * F ^ 2 ≤ 7.84 * A * F ^ 2 := by nlinarith
  linarith

end ReviewSecond
