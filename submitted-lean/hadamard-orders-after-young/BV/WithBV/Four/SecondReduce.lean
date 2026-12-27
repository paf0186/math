/- Source: claude-review-four, Young/Review/SecondReduce.lean. -/
import WithBV.Four.SecondPairs
import WithBV.Four.ClassMass

/-!
# The second moment from (eq:four-large) and the Holder integrals

four-second.tex: pairs with `v = v'` or `u = u'` are counted directly
(an arithmetic progression count and a gcd sum). The other pairs use
(eq:four-large), stated as `FourLarge`, and the combined Holder integral
`int g 1_{g | v-v'} G(D)^2 dmu << 1`, stated as `HolderSum`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- `G(k) = prod_{p | k} (1 + 4/p)`. -/
noncomputable def Gf (k : ℕ) : ℝ := ∏ p ∈ k.primeFactors, (1 + 4/(p:ℝ))

/-- `D = L L' prod_{i<j} (r_i - r_j)` with `r = (v, v', u+1, u'+1)`. -/
def Dz (L v L' v' : ℕ) : ℤ :=
  (L:ℤ) * L' * (((v:ℤ) - v') * ((v:ℤ) - (L - v + 1)) * ((v:ℤ) - (L' - v' + 1)) *
    ((v':ℤ) - (L - v + 1)) * ((v':ℤ) - (L' - v' + 1)) * (((L:ℤ) - v + 1) - (L' - v' + 1)))

/-- (eq:four-large), weighted by the four large logarithms. -/
def FourLarge : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ L ∈ Ls (Yof X), ∀ v ∈ Vs (Yof X), ∀ L' ∈ Ls (Yof X), ∀ v' ∈ Vs (Yof X),
      v ≠ v' → (L:ℤ) - v ≠ (L':ℤ) - v' →
        Nq (X / Yof X) L v L' v' ≤
          C * X * Nat.gcd L L' / Yof X ^ 2 * Gf (Dz L v L' v').natAbs ^ 2

/-- The Holder integral `int g 1_{g | v-v'} G(D)^2 dmu << 1`, unnormalized. -/
def HolderSum : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X), ∑ v' ∈ Vs (Yof X),
      (if v ≠ v' ∧ (L:ℤ) - v ≠ (L':ℤ) - v' ∧ ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
        w2 L v * w2 L' v' * Nat.gcd L L' * Gf (Dz L v L' v').natAbs ^ 2 else 0) ≤
      C * Yof X ^ 4

theorem lam_le {m : ℕ} {M : ℝ} (hM : 1 ≤ M) (h : (m:ℝ) ≤ M) : lam m ≤ log M := by
  unfold lam; split
  · rename_i hp
    have : (1:ℝ) < m := by exact_mod_cast hp.one_lt
    exact log_le_log (by linarith) h
  · exact log_nonneg hM

/-- No coincidences unless `gcd(L, L')` divides `v - v'`. -/
theorem Nq_compat (Q : ℝ) (L v L' v' : ℕ) (h : ¬ ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v')) :
    Nq Q L v L' v' = 0 := by
  unfold Nq
  refine sum_eq_zero fun q _ => sum_eq_zero fun q' _ => ?_
  rw [if_neg]
  intro he
  apply h
  have : (v:ℤ) - v' = (q':ℤ) * L' - (q:ℤ) * L := by
    have := congrArg (fun n : ℕ => (n:ℤ)) he; push_cast at this; linarith
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right L L')) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left L L')) _)

theorem Nq_nonneg (Q : ℝ) (L v L' v' : ℕ) : 0 ≤ Nq Q L v L' v' := by
  unfold Nq
  refine sum_nonneg fun q _ => sum_nonneg fun q' _ => ?_
  split
  · have := lam_nonneg; exact mul_nonneg (mul_nonneg (mul_nonneg (this _) (this _)) (this _)) (this _)
  · exact le_rfl

/-- The direct count: `N <= B^4 (Q gcd(L,L')/L' + 1)` when every relevant
prime weight is at most `B`. -/
theorem Nq_le (Q B : ℝ) (L v L' v' : ℕ) (hL' : 0 < L') (hQ : 0 ≤ Q) (B0 : 0 ≤ B)
    (hB : ∀ q ∈ Qs Q, ∀ q' ∈ Qs Q, lam q * lam q' * lam (pv L v q) * lam (pv L' v' q') ≤ B^4) :
    Nq Q L v L' v' ≤ B^4 * (Q * Nat.gcd L L' / L' + 1) := by
  unfold Nq
  have each : ∀ q ∈ Qs Q, ∑ q' ∈ Qs Q, (if q*L + v = q'*L' + v' then
      lam q * lam q' * lam (pv L v q) * lam (pv L' v' q') else 0) ≤
      B^4 * (if q*L + v ≡ v' [MOD L'] then 1 else 0) := by
    intro q hq
    rw [← sum_filter]
    have one : ((Qs Q).filter (fun q' => q*L + v = q'*L' + v')).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      have e1 := (mem_filter.mp ha).2; have e2 := (mem_filter.mp hb).2
      have : a * L' = b * L' := by omega
      exact Nat.eq_of_mul_eq_mul_right hL' this
    by_cases hc : q*L + v ≡ v' [MOD L']
    · rw [if_pos hc, mul_one]
      calc _ ≤ ∑ q' ∈ (Qs Q).filter (fun q' => q*L + v = q'*L' + v'), B^4 :=
            sum_le_sum fun q' hq' => hB q hq q' (mem_filter.mp hq').1
        _ = ((Qs Q).filter (fun q' => q*L + v = q'*L' + v')).card * B^4 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * B^4 := mul_le_mul_of_nonneg_right (by exact_mod_cast one) (by positivity)
        _ = B^4 := one_mul _
    · rw [if_neg hc, mul_zero]
      have : (Qs Q).filter (fun q' => q*L + v = q'*L' + v') = ∅ := by
        rw [filter_eq_empty_iff]
        intro q' _ he
        apply hc
        rw [he]
        exact (Nat.ModEq.add_right v' (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left L' q'))).trans
          (by simp [Nat.ModEq])
      rw [this, sum_empty]
  calc _ ≤ ∑ q ∈ Qs Q, B^4 * (if q*L + v ≡ v' [MOD L'] then (1:ℝ) else 0) := sum_le_sum each
    _ = B^4 * ((Qs Q).filter (fun q => q*L + v ≡ v' [MOD L'])).card := by
        rw [← mul_sum, sum_boole]
    _ ≤ B^4 * (((range (⌊Q⌋₊+1)).filter (fun q => q*L + v ≡ v' [MOD L'])).card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    _ ≤ B^4 * ((⌊Q⌋₊ : ℝ) * Nat.gcd L L' / L' + 1) :=
        mul_le_mul_of_nonneg_left (Arith.ap_count _ _ _ _ _ hL') (by positivity)
    _ ≤ B^4 * (Q * Nat.gcd L L' / L' + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ
        have : (⌊Q⌋₊ : ℝ) * Nat.gcd L L' / L' ≤ Q * Nat.gcd L L' / L' := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        linarith

/-- Discarded pairs: `v = v'` or `u = u'`. -/
def disc (L v L' v' : ℕ) : Prop := v = v' ∨ (L:ℤ) - v = (L':ℤ) - v'

theorem disc_count (Vset : Finset ℕ) (L L' v : ℕ) :
    ((Vset.filter fun v' => disc L v L' v').card : ℝ) ≤ 2 := by
  have sub : Vset.filter (fun v' => disc L v L' v') ⊆ {v, (((L':ℤ) - L + v).toNat)} := by
    intro v' hv'
    rcases (mem_filter.mp hv').2 with h | h
    · simp [h]
    · simp only [mem_insert, mem_singleton]; right; omega
  have := card_le_card sub
  have : ({v, (((L':ℤ) - L + v).toNat)} : Finset ℕ).card ≤ 2 := card_le_two
  exact_mod_cast (by omega : (Vset.filter fun v' => disc L v L' v').card ≤ 2)

/-- The sum of `Q gcd(L,L')/L' + 1` over discarded quadruples. -/
theorem disc_sum (Y Q : ℝ) (hY : 1 ≤ Y) (hQ : 0 ≤ Q) :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
      (if disc L v L' v' then Q * Nat.gcd L L' / L' + 1 else 0) ≤
      2 * (6*Y+1) * (Q / (7*Y) * (8*Y)^2 * (1 + log (8*Y)) + (8*Y+1)^2) := by
  set N := ⌊8*Y⌋₊
  have LsI : Ls Y ⊆ Icc 1 N := by
    intro L hL
    obtain ⟨hr, h7, -, -⟩ := mem_filter.mp hL
    refine mem_Icc.mpr ⟨?_, Nat.lt_succ_iff.mp (mem_range.mp hr)⟩
    have : (1:ℝ) ≤ L := by linarith
    exact_mod_cast this
  have L7 : ∀ L ∈ Ls Y, 7*Y ≤ (L:ℝ) := fun L hL => (mem_filter.mp hL).2.1
  have cardL : ((Ls Y).card : ℝ) ≤ 8*Y+1 := by
    have : (Ls Y).card ≤ N + 1 := (card_le_card (filter_subset _ _)).trans (by simp [N])
    have h2 : (N:ℝ) ≤ 8*Y := Nat.floor_le (by linarith)
    have : ((Ls Y).card : ℝ) ≤ N + 1 := by exact_mod_cast this
    linarith
  have cardV : ((Vs Y).card : ℝ) ≤ 6*Y+1 := by
    have : (Vs Y).card ≤ ⌊6*Y⌋₊ + 1 := (card_le_card (filter_subset _ _)).trans (by simp)
    have h2 : (⌊6*Y⌋₊:ℝ) ≤ 6*Y := Nat.floor_le (by linarith)
    have : ((Vs Y).card : ℝ) ≤ ⌊6*Y⌋₊ + 1 := by exact_mod_cast this
    linarith
  -- bound each (L, L') block
  have block : ∀ L ∈ Ls Y, ∀ L' ∈ Ls Y, ∑ v ∈ Vs Y, ∑ v' ∈ Vs Y,
      (if disc L v L' v' then Q * Nat.gcd L L' / L' + 1 else 0) ≤
      2 * (6*Y+1) * (Q / (7*Y) * Nat.gcd L L' + 1) := by
    intro L _ L' hL'
    have term : Q * Nat.gcd L L' / L' + 1 ≤ Q / (7*Y) * Nat.gcd L L' + 1 := by
      have := L7 L' hL'
      have : Q * Nat.gcd L L' / L' ≤ Q * Nat.gcd L L' / (7*Y) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) this
      rw [div_mul_eq_mul_div]; linarith [this.trans_eq (by ring : Q * Nat.gcd L L' / (7*Y) = Q * Nat.gcd L L' / (7*Y))]
    have tnn : 0 ≤ Q / (7*Y) * Nat.gcd L L' + 1 := by positivity
    calc _ ≤ ∑ v ∈ Vs Y, ∑ v' ∈ Vs Y, (if disc L v L' v' then Q / (7*Y) * Nat.gcd L L' + 1 else 0) :=
          sum_le_sum fun v _ => sum_le_sum fun v' _ => by split <;> [exact term; exact le_rfl]
      _ = ∑ v ∈ Vs Y, ((Vs Y).filter (fun v' => disc L v L' v')).card *
            (Q / (7*Y) * Nat.gcd L L' + 1) := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Vs Y, 2 * (Q / (7*Y) * Nat.gcd L L' + 1) :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (disc_count _ L L' v) tnn
      _ = (Vs Y).card * (2 * (Q / (7*Y) * Nat.gcd L L' + 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (6*Y+1) * (2 * (Q / (7*Y) * Nat.gcd L L' + 1)) :=
          mul_le_mul_of_nonneg_right cardV (by positivity)
      _ = 2 * (6*Y+1) * (Q / (7*Y) * Nat.gcd L L' + 1) := by ring
  have gs := Arith.gcd_sum N (Ls Y) LsI
  have Nle : (N:ℝ) ≤ 8*Y := Nat.floor_le (by linarith)
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.le_floor (by norm_num; linarith : ((1:ℕ):ℝ) ≤ 8*Y)
  have logN : log (N:ℝ) ≤ log (8*Y) := log_le_log (by linarith) Nle
  have gs' : ∑ L ∈ Ls Y, ∑ L' ∈ Ls Y, (Nat.gcd L L' : ℝ) ≤ (8*Y)^2 * (1 + log (8*Y)) := by
    refine gs.trans ?_
    have : (N:ℝ)^2 ≤ (8*Y)^2 := pow_le_pow_left₀ (by linarith) Nle 2
    have l0 : 0 ≤ log (N:ℝ) := log_nonneg N1
    nlinarith
  calc _ = ∑ L ∈ Ls Y, ∑ L' ∈ Ls Y, ∑ v ∈ Vs Y, ∑ v' ∈ Vs Y,
        (if disc L v L' v' then Q * Nat.gcd L L' / L' + 1 else 0) := by
        refine sum_congr rfl fun L _ => sum_comm
    _ ≤ ∑ L ∈ Ls Y, ∑ L' ∈ Ls Y, 2 * (6*Y+1) * (Q / (7*Y) * Nat.gcd L L' + 1) :=
        sum_le_sum fun L hL => sum_le_sum fun L' hL' => block L hL L' hL'
    _ = 2 * (6*Y+1) * (Q / (7*Y) * ∑ L ∈ Ls Y, ∑ L' ∈ Ls Y, (Nat.gcd L L' : ℝ) +
          (Ls Y).card * (Ls Y).card) := by
        simp only [mul_add, sum_add_distrib, ← mul_sum, mul_one, sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 * (6*Y+1) * (Q / (7*Y) * ((8*Y)^2 * (1 + log (8*Y))) + (8*Y+1)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have c2 : ((Ls Y).card : ℝ) * (Ls Y).card ≤ (8*Y+1)^2 := by
          rw [sq]; exact mul_le_mul cardL cardL (by positivity) (by positivity)
        have : Q / (7*Y) * ∑ L ∈ Ls Y, ∑ L' ∈ Ls Y, (Nat.gcd L L' : ℝ) ≤
            Q / (7*Y) * ((8*Y)^2 * (1 + log (8*Y))) :=
          mul_le_mul_of_nonneg_left gs' (by positivity)
        linarith
    _ = 2 * (6*Y+1) * (Q / (7*Y) * (8*Y)^2 * (1 + log (8*Y)) + (8*Y+1)^2) := by ring

/-- Every prime weight in the box is at most `log(4X)`. -/
theorem box_lam {X : ℝ} (hX : exp 1024 ≤ X) {L v q : ℕ} (hL : L ∈ Ls (Yof X)) (hv : v ∈ Vs (Yof X))
    (hq : q ∈ Qs (X / Yof X)) :
    lam (L-1) ≤ log (4*X) ∧ lam (2*v-1) ≤ log (4*X) ∧ lam (2*L-2*v-1) ≤ log (4*X) ∧
      lam q ≤ log (4*X) ∧ lam (pv L v q) ≤ log (4*X) := by
  have X0 : 0 < X := (exp_pos _).trans_le hX
  have Y0 := Yof_pos X
  have QY : 4 * Yof X ≤ X := Q_ge X hX
  have Y1 : 1 ≤ Yof X := one_le_exp (rpow_nonneg (log_nonneg (by
    have := add_one_le_exp (1024:ℝ); linarith)) _)
  obtain ⟨-, L1, L2, -⟩ := mem_filter.mp hL
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp hv
  obtain ⟨-, q1, q2, -⟩ := mem_filter.mp hq
  have M1 : (1:ℝ) ≤ 4*X := by linarith
  have vL : v < L := by have : (v:ℝ) < L := by linarith
                        exact_mod_cast this
  refine ⟨lam_le M1 ?_, lam_le M1 ?_, lam_le M1 ?_, lam_le M1 ?_, lam_le M1 ?_⟩
  · have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    linarith
  · have : ((2*v-1:ℕ):ℝ) ≤ 2*v := by exact_mod_cast (show 2*v-1 ≤ 2*v by omega)
    linarith
  · have : ((2*L-2*v-1:ℕ):ℝ) ≤ 2*L := by exact_mod_cast (show 2*L-2*v-1 ≤ 2*L by omega)
    linarith
  · have : X / Yof X / 3 ≤ 4*X := by
      rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · have hp : ((pv L v q : ℕ):ℝ) ≤ q*L + v := by unfold pv; exact_mod_cast (by omega)
    have h1 : (q:ℝ)*L ≤ X / Yof X / 3 * (7.01 * Yof X) :=
      mul_le_mul q2 L2 (by positivity) (by positivity)
    have h2 : X / Yof X / 3 * (7.01 * Yof X) = 7.01/3 * X := by field_simp
    nlinarith

/-- `B^10` times the discarded bound is at most `XY^2` for large `X`. -/
theorem disc_small : ∀ᶠ X : ℝ in atTop,
    log (4*X)^10 * (2 * (6*Yof X+1) * (X / Yof X / (7*Yof X) * (8*Yof X)^2 *
      (1 + log (8*Yof X)) + (8*Yof X+1)^2)) ≤ X * Yof X ^ 2 := by
  have e1 := Recip.polylog_le_exp 11 (K := 2^21) (c := 1) (by norm_num) (by norm_num)
  have e2 := Recip.polylog_le 10 (K := 2^22) (by norm_num)
  filter_upwards [e1, e2, eventually_ge_atTop (exp 1024)] with X e1 e2 big
  have X0 : 0 < X := (exp_pos _).trans_le big
  have lX : 1024 ≤ log X := by simpa using log_le_log (exp_pos _) big
  set Y := Yof X
  have Y0 : 0 < Y := Yof_pos X
  have Y1 : 1 ≤ Y := one_le_exp (rpow_nonneg (by linarith) _)
  have QY := Q_ge X big
  have Ybig : exp (1 * √(log X)) ≤ Y := by
    unfold Y Yof; apply exp_le_exp.mpr
    rw [one_mul, sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have Ysmall : Y ≤ √X := by
    have := rpow_half lX
    unfold Y Yof
    rw [← exp_log (sqrt_pos.mpr X0), log_sqrt X0.le]
    exact exp_le_exp.mpr this
  have sX : √X * √X = X := mul_self_sqrt X0.le
  -- B = log(3X) <= 2 log X, and log(8Y) <= B
  set B := log (4*X)
  have B1 : log X ≤ B := log_le_log X0 (by linarith)
  have B2 : B ≤ 2 * log X := by
    have : log (4*X) ≤ log (X*X) := log_le_log (by positivity) (by nlinarith)
    rw [log_mul X0.ne' X0.ne'] at this; linarith
  have l8 : log (8*Y) ≤ B := log_le_log (by positivity) (by linarith)
  have B0 : 1 ≤ B := by linarith
  -- simplify the bracket
  have br : 2 * (6*Y+1) * (X / Y / (7*Y) * (8*Y)^2 * (1 + log (8*Y)) + (8*Y+1)^2) ≤
      256 * X * Y * B + 1134 * Y^3 := by
    have e : X / Y / (7*Y) * (8*Y)^2 = 64/7 * X := by field_simp; ring
    rw [e]
    have h1 : 2 * (6*Y+1) * (64/7 * X * (1 + log (8*Y))) ≤ 2 * (7*Y) * (64/7 * X * (2*B)) := by
      have l0' : 0 ≤ log (8*Y) := log_nonneg (by linarith)
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      have l0 : 0 ≤ log (8*Y) := log_nonneg (by linarith)
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 * (6*Y+1) * (8*Y+1)^2 ≤ 2 * (7*Y) * (9*Y)^2 := by
      apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (by positivity) (by positivity)
    nlinarith
  -- the two pieces
  have p1 : B^10 * (256 * X * Y * B) ≤ X * Y^2 / 2 := by
    have : 2^21 * log X ^ 11 ≤ Y := by linarith
    have hB : B^11 ≤ 2^11 * log X ^ 11 := by
      calc B^11 ≤ (2 * log X)^11 := pow_le_pow_left₀ (by linarith) B2 11
        _ = 2^11 * log X ^ 11 := by ring
    have : 512 * B^11 ≤ Y := by nlinarith
    have XY0 : 0 < X * Y := by positivity
    nlinarith
  have p2 : B^10 * (1134 * Y^3) ≤ X * Y^2 / 2 := by
    have hB : B^10 ≤ 2^10 * log X ^ 10 := by
      calc B^10 ≤ (2 * log X)^10 := pow_le_pow_left₀ (by linarith) B2 10
        _ = 2^10 * log X ^ 10 := by ring
    have : 2268 * B^10 ≤ √X := by nlinarith
    have : 2268 * B^10 * Y ≤ X := by
      calc 2268 * B^10 * Y ≤ √X * √X :=
            mul_le_mul this Ysmall (by positivity) (sqrt_nonneg X)
        _ = X := sX
    have Y20 : 0 ≤ Y^2 := sq_nonneg Y
    nlinarith
  have B10 : 0 ≤ B^10 := by positivity
  calc B^10 * (2 * (6*Y+1) * (X / Y / (7*Y) * (8*Y)^2 * (1 + log (8*Y)) + (8*Y+1)^2))
      ≤ B^10 * (256 * X * Y * B + 1134 * Y^3) := mul_le_mul_of_nonneg_left br B10
    _ ≤ X * Y^2 := by nlinarith

theorem w2_nonneg (L v : ℕ) : 0 ≤ w2 L v := by
  unfold w2; have := lam_nonneg; exact mul_nonneg (mul_nonneg (this _) (this _)) (this _)

theorem w2_le {X : ℝ} (hX : exp 1024 ≤ X) {L v : ℕ} (hL : L ∈ Ls (Yof X)) (hv : v ∈ Vs (Yof X)) :
    w2 L v ≤ log (4*X) ^ 3 := by
  have X0 : 0 < X := (exp_pos _).trans_le hX
  have QY : 4 * Yof X ≤ X := Q_ge X hX
  obtain ⟨-, L1, L2, -⟩ := mem_filter.mp hL
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp hv
  have Y0 := Yof_pos X
  have M1 : (1:ℝ) ≤ 4*X := by
    have : (1:ℝ) ≤ X := le_trans (by have := add_one_le_exp (1024:ℝ); linarith) hX
    linarith
  have a : lam (L-1) ≤ log (4*X) := lam_le M1 (by
    have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    linarith)
  have b : lam (2*v-1) ≤ log (4*X) := lam_le M1 (by
    have : ((2*v-1:ℕ):ℝ) ≤ 2*v := by exact_mod_cast (show 2*v-1 ≤ 2*v by omega)
    linarith)
  have c : lam (2*L-2*v-1) ≤ log (4*X) := lam_le M1 (by
    have : ((2*L-2*v-1:ℕ):ℝ) ≤ 2*L := by exact_mod_cast (show 2*L-2*v-1 ≤ 2*L by omega)
    linarith)
  have l := lam_nonneg
  unfold w2
  calc lam (L-1) * lam (2*v-1) * lam (2*L-2*v-1) ≤ log (4*X) * log (4*X) * log (4*X) :=
        mul_le_mul (mul_le_mul a b (l _) (by linarith [l (L-1)])) c (l _)
          (by nlinarith [l (L-1)])
    _ = log (4*X) ^ 3 := by ring

/-- The second moment from (eq:four-large) and the Holder integral. -/
theorem secondMoment_of_parts (fl : FourLarge) (hs : HolderSum) : SecondMoment := by
  obtain ⟨C, hC, efl⟩ := fl
  obtain ⟨C', hC', ehs⟩ := hs
  refine ⟨C * C' + 1, by positivity, ?_⟩
  filter_upwards [efl, ehs, disc_small, eventually_ge_atTop (exp 1024)] with X hfl hhs hds big
  have X0 : 0 < X := (exp_pos _).trans_le big
  have Y0 : 0 < Yof X := Yof_pos X
  have Y1 : 1 ≤ Yof X := one_le_exp (rpow_nonneg (log_nonneg (by
    have : (1:ℝ) ≤ exp 1024 := one_le_exp (by norm_num)
    linarith)) _)
  have Q0 : 0 ≤ X / Yof X := by positivity
  have B0 : 0 ≤ log (4*X) := log_nonneg (by
    have : (1:ℝ) ≤ exp 1024 := one_le_exp (by norm_num)
    linarith)
  rw [sum_sq_T]
  have term : ∀ L ∈ Ls (Yof X), ∀ v ∈ Vs (Yof X), ∀ L' ∈ Ls (Yof X), ∀ v' ∈ Vs (Yof X),
      w2 L v * w2 L' v' * Nq (X / Yof X) L v L' v' ≤
        log (4*X)^10 * (if disc L v L' v' then X / Yof X * Nat.gcd L L' / L' + 1 else 0) +
        C * X / Yof X^2 * (if v ≠ v' ∧ (L:ℤ) - v ≠ (L':ℤ) - v' ∧
          ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
          w2 L v * w2 L' v' * Nat.gcd L L' * Gf (Dz L v L' v').natAbs ^ 2 else 0) := by
    intro L hL v hv L' hL' v' hv'
    have w0 := w2_nonneg L v; have w0' := w2_nonneg L' v'
    have wb := w2_le big hL hv; have wb' := w2_le big hL' hv'
    by_cases hd : disc L v L' v'
    · rw [if_pos hd, if_neg (fun h => by
        rcases hd with h1 | h1
        · exact h.1 h1
        · exact h.2.1 h1), mul_zero, add_zero]
      have L'0 : 0 < L' := by
        have := (mem_filter.mp hL').2.1
        have : (0:ℝ) < L' := by linarith
        exact_mod_cast this
      have nq := Nq_le (X / Yof X) (log (4*X)) L v L' v' L'0 Q0 B0 (fun q hq q' hq' => by
        obtain ⟨-, -, -, a, b⟩ := box_lam big hL hv hq
        obtain ⟨-, -, -, a', b'⟩ := box_lam big hL' hv' hq'
        have l := lam_nonneg
        calc lam q * lam q' * lam (pv L v q) * lam (pv L' v' q')
            ≤ log (4*X) * log (4*X) * log (4*X) * log (4*X) := by
              gcongr <;> first | exact l _ | assumption
          _ = log (4*X)^4 := by ring)
      have T0 : 0 ≤ X / Yof X * Nat.gcd L L' / L' + 1 := by positivity
      calc w2 L v * w2 L' v' * Nq (X / Yof X) L v L' v'
          ≤ log (4*X)^3 * log (4*X)^3 * (log (4*X)^4 * (X / Yof X * Nat.gcd L L' / L' + 1)) :=
            mul_le_mul (mul_le_mul wb wb' w0' (by positivity)) nq (Nq_nonneg _ _ _ _ _)
              (by positivity)
        _ = log (4*X)^10 * (X / Yof X * Nat.gcd L L' / L' + 1) := by ring
    · rw [if_neg hd, mul_zero, zero_add]
      have hne : v ≠ v' := fun h => hd (Or.inl h)
      have hu : (L:ℤ) - v ≠ (L':ℤ) - v' := fun h => hd (Or.inr h)
      by_cases hc : ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v')
      · rw [if_pos ⟨hne, hu, hc⟩]
        have h := hfl L hL v hv L' hL' v' hv' hne hu
        calc w2 L v * w2 L' v' * Nq (X / Yof X) L v L' v'
            ≤ w2 L v * w2 L' v' * (C * X * Nat.gcd L L' / Yof X ^ 2 *
                Gf (Dz L v L' v').natAbs ^ 2) :=
              mul_le_mul_of_nonneg_left h (mul_nonneg w0 w0')
          _ = C * X / Yof X^2 * (w2 L v * w2 L' v' * Nat.gcd L L' *
                Gf (Dz L v L' v').natAbs ^ 2) := by ring
      · rw [if_neg (fun h => hc h.2.2), mul_zero, Nq_compat _ _ _ _ _ hc, mul_zero]
  have ds := disc_sum (Yof X) (X / Yof X) Y1 Q0
  calc _ ≤ ∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X), ∑ v' ∈ Vs (Yof X),
        (log (4*X)^10 * (if disc L v L' v' then X / Yof X * Nat.gcd L L' / L' + 1 else 0) +
        C * X / Yof X^2 * (if v ≠ v' ∧ (L:ℤ) - v ≠ (L':ℤ) - v' ∧
          ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
          w2 L v * w2 L' v' * Nat.gcd L L' * Gf (Dz L v L' v').natAbs ^ 2 else 0)) :=
        sum_le_sum fun L hL => sum_le_sum fun v hv => sum_le_sum fun L' hL' =>
          sum_le_sum fun v' hv' => term L hL v hv L' hL' v' hv'
    _ = log (4*X)^10 * (∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X), ∑ v' ∈ Vs (Yof X),
          (if disc L v L' v' then X / Yof X * Nat.gcd L L' / L' + 1 else 0)) +
        C * X / Yof X^2 * (∑ L ∈ Ls (Yof X), ∑ v ∈ Vs (Yof X), ∑ L' ∈ Ls (Yof X),
          ∑ v' ∈ Vs (Yof X), (if v ≠ v' ∧ (L:ℤ) - v ≠ (L':ℤ) - v' ∧
          ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
          w2 L v * w2 L' v' * Nat.gcd L L' * Gf (Dz L v L' v').natAbs ^ 2 else 0)) := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ X * Yof X^2 + C * X / Yof X^2 * (C' * Yof X^4) := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_left ds (by positivity)).trans hds
        · exact mul_le_mul_of_nonneg_left hhs (by positivity)
    _ = (C * C' + 1) * X * Yof X^2 := by field_simp; ring

end Young.Review
