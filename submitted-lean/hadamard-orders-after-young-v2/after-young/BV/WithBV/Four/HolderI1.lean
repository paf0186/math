/- Source: claude-review-four, Young/Review/HolderI1.lean. -/
import WithBV.Four.HolderI2
import WithBV.Four.Converge

/-!
# The first Holder integral (four-second.tex, (eq:four-holder))

`sum w(L,v) w(L',v') g^(3/2) 1_{g | v-v'} << Y^4` with `g = gcd(L, L')`.
For `g <= Y^(1/10)` relax `gcd = g` to `g | L, L'` and sum over the common
class of `v, v'` modulo `g`, using Young's Lemma 5.2 at modulus `g`; for
larger `g` count directly.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- `sum_{g > H} g^(-3/2) <= 2/sqrt H`. -/
theorem tail32 (H N : ℕ) (hH : 1 ≤ H) :
    ∑ g ∈ Icc (H+1) N, 1 / ((g:ℝ) * √g) ≤ 2 / √H := by
  have key : ∀ g : ℕ, 2 ≤ g → 1 / ((g:ℝ) * √g) ≤ 2 * (1 / √((g-1:ℕ):ℝ) - 1 / √g) := by
    intro g hg
    set a := √((g-1:ℕ):ℝ)
    set b := √(g:ℝ)
    have h1 : (1:ℝ) ≤ ((g-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ g-1)
    have a1 : 1 ≤ a := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt h1
    have ab : a ≤ b := sqrt_le_sqrt (by exact_mod_cast (by omega : g-1 ≤ g))
    have ha : a^2 = (g:ℝ) - 1 := by
      rw [sq_sqrt (by positivity), Nat.cast_sub (by omega)]; push_cast; ring
    have hb : b^2 = (g:ℝ) := sq_sqrt (by positivity)
    have b0 : 0 < b := by linarith
    have a0 : 0 < a := by linarith
    rw [show (g:ℝ) * b = b^3 by rw [← hb]; ring]
    rw [div_sub_div _ _ a0.ne' b0.ne', show 2 * ((1*b - a*1)/(a*b)) = (b - a)*2/(a*b) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have f : (b - a) * (b + a) = 1 := by nlinarith
    have k : 1 ≤ (b - a) * 2 * b := by nlinarith
    have abb : a * b ≤ b^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ b^2)]
  -- telescoping
  have tel : ∀ M : ℕ, ∑ g ∈ Icc (H+1) (H+M), 1 / ((g:ℝ) * √g) ≤
      2 * (1 / √(H:ℝ) - 1 / √((H+M:ℕ):ℝ)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show H + (M+1) = (H+M) + 1 by ring, sum_Icc_succ_top (by omega)]
      have := key (H+M+1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      linarith
  rcases Nat.lt_or_ge N (H+1) with h | h
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  · obtain ⟨M, rfl⟩ : ∃ M, N = H + M := ⟨N - H, by omega⟩
    have := tel M
    have : 0 ≤ 2 * (1 / √((H+M:ℕ):ℝ)) := by positivity
    have e : 2 / √(H:ℝ) = 2 * (1 / √(H:ℝ)) := by ring
    linarith

/-- Multiples of `g` in `Ls`. -/
theorem card_mult (Y : ℝ) (hY : 1 ≤ Y) (g : ℕ) (hg : 1 ≤ g) :
    (((Ls Y).filter (fun L : ℕ => g ∣ L)).card : ℝ) ≤ 8 * Y / g := by
  have sub : (Ls Y).filter (fun L : ℕ => g ∣ L) ⊆ (Ioc 0 ⌊8*Y⌋₊).filter (g ∣ ·) := by
    intro L hL
    obtain ⟨h1, h2⟩ := mem_filter.mp hL
    obtain ⟨hr, h7, -, -⟩ := mem_filter.mp h1
    have : (0:ℝ) < L := by linarith
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast this,
      Nat.lt_succ_iff.mp (mem_range.mp hr)⟩, h2⟩
  have c := card_le_card sub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at c
  have g0 : (0:ℝ) < g := by exact_mod_cast hg
  calc (((Ls Y).filter (fun L : ℕ => g ∣ L)).card : ℝ) ≤ ((⌊8*Y⌋₊ / g : ℕ) : ℝ) := by
        exact_mod_cast c
    _ ≤ (⌊8*Y⌋₊ : ℝ) / g := Nat.cast_div_le
    _ ≤ 8 * Y / g := div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) g0.le

/-- Pairs `(v, v')` in `Vs` congruent modulo `g`. -/
theorem card_cong (Y : ℝ) (hY : 1 ≤ Y) (g : ℕ) (hg : 1 ≤ g) (v : ℕ) :
    (((Vs Y).filter (fun v' : ℕ => ((g:ℕ):ℤ) ∣ (v:ℤ) - v')).card : ℝ) ≤ 6 * Y / g + 1 := by
  have sub : (Vs Y).filter (fun v' : ℕ => ((g:ℕ):ℤ) ∣ (v:ℤ) - v') ⊆
      (range (⌊6*Y⌋₊+1)).filter (fun q => q * 1 + 0 ≡ v [MOD g]) := by
    intro v' hv'
    obtain ⟨h1, h2⟩ := mem_filter.mp hv'
    refine mem_filter.mpr ⟨(mem_filter.mp h1).1, ?_⟩
    simp only [mul_one, add_zero]
    exact (Nat.modEq_iff_dvd.mpr (by exact_mod_cast h2))
  have c := Arith.ap_count ⌊6*Y⌋₊ 1 g 0 v (by omega)
  rw [Nat.gcd_one_left, Nat.cast_one, mul_one] at c
  have g0 : (0:ℝ) < g := by exact_mod_cast hg
  calc _ ≤ (((range (⌊6*Y⌋₊+1)).filter (fun q => q * 1 + 0 ≡ v [MOD g])).card : ℝ) := by
        exact_mod_cast card_le_card sub
    _ ≤ (⌊6*Y⌋₊ : ℝ) / g + 1 := c
    _ ≤ 6 * Y / g + 1 := by
        have := div_le_div_of_nonneg_right (Nat.floor_le (by linarith : (0:ℝ) ≤ 6*Y)) g0.le
        linarith

/-- `Q(h) = sum over (L,v,L',v') with h | L, L', v - v' of w w'`. -/
noncomputable def Qh (Y : ℝ) (h : ℕ) : ℝ :=
  ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
    (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then w2 L v * w2 L' v' else 0)

/-- Relax `gcd = g` to `h | L, L', v-v'` over all `h <= 8Y`. -/
theorem I1_le_Q (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
      (if ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
        w2 L v * w2 L' v' * (Nat.gcd L L' * √(Nat.gcd L L')) else 0) ≤
      ∑ h ∈ Icc 1 ⌊8*Y⌋₊, (h * √h) * Qh Y h := by
  have pw : ∀ L ∈ Ls Y, ∀ v ∈ Vs Y, ∀ L' ∈ Ls Y, ∀ v' ∈ Vs Y,
      (if ((Nat.gcd L L' : ℤ) ∣ (v:ℤ) - v') then
        w2 L v * w2 L' v' * (Nat.gcd L L' * √(Nat.gcd L L')) else 0) ≤
      ∑ h ∈ Icc 1 ⌊8*Y⌋₊, (h * √h) *
        (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then w2 L v * w2 L' v' else 0) := by
    intro L hL v _ L' _ v' _
    have nn : ∀ h ∈ Icc 1 ⌊8*Y⌋₊, 0 ≤ (h * √h) *
        (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then w2 L v * w2 L' v' else (0:ℝ)) :=
      fun h _ => mul_nonneg (by positivity) (ite_nonneg (ww_nonneg _ _ _ _) le_rfl)
    split
    · rename_i hd
      have L1 : 1 ≤ L := by
        have := (rngL hL).1; have : (1:ℝ) ≤ L := by linarith
        exact_mod_cast this
      have g1 : 1 ≤ Nat.gcd L L' := Nat.gcd_pos_of_pos_left _ (by omega)
      have gN : Nat.gcd L L' ≤ ⌊8*Y⌋₊ := (Nat.gcd_le_left _ (by omega)).trans
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hL).1))
      have mem : Nat.gcd L L' ∈ Icc 1 ⌊8*Y⌋₊ := mem_Icc.mpr ⟨g1, gN⟩
      refine le_trans (le_of_eq ?_) (single_le_sum nn mem)
      rw [if_pos ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, hd⟩]; ring
    · exact sum_nonneg nn
  calc _ ≤ ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
        ∑ h ∈ Icc 1 ⌊8*Y⌋₊, (h * √h) *
          (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then w2 L v * w2 L' v' else 0) :=
        sum_le_sum fun L hL => sum_le_sum fun v hv => sum_le_sum fun L' hL' =>
          sum_le_sum fun v' hv' => pw L hL v hv L' hL' v' hv'
    _ = _ := by
        unfold Qh
        simp only [mul_sum]
        calc _ = ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ h ∈ Icc 1 ⌊8*Y⌋₊, ∑ v' ∈ Vs Y,
              (h * √h) * (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then
                w2 L v * w2 L' v' else 0) :=
              sum_congr rfl fun L _ => sum_congr rfl fun v _ => sum_congr rfl fun L' _ => sum_comm
          _ = ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ h ∈ Icc 1 ⌊8*Y⌋₊, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
              (h * √h) * (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then
                w2 L v * w2 L' v' else 0) :=
              sum_congr rfl fun L _ => sum_congr rfl fun v _ => sum_comm
          _ = ∑ L ∈ Ls Y, ∑ h ∈ Icc 1 ⌊8*Y⌋₊, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
              (h * √h) * (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then
                w2 L v * w2 L' v' else 0) :=
              sum_congr rfl fun L _ => sum_comm
          _ = _ := sum_comm

/-- `Φ(h, c) = sum over h | L, v ≡ c (mod h) of w(L, v)`. -/
noncomputable def Phi (Y : ℝ) (h c : ℕ) : ℝ :=
  ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, (if h ∣ L ∧ v % h = c then w2 L v else 0)

theorem dvd_sub_iff (h v v' : ℕ) : ((h:ℕ):ℤ) ∣ (v:ℤ) - v' ↔ v % h = v' % h := by
  rw [← Nat.modEq_iff_dvd]
  exact ⟨fun e => e.symm, fun e => e.symm⟩

/-- The common class decomposition. -/
theorem Q_eq (Y : ℝ) (h : ℕ) (hh : 1 ≤ h) : Qh Y h = ∑ c ∈ range h, Phi Y h c ^ 2 := by
  set f : ℕ → ℕ → ℕ → ℝ := fun c L v => if h ∣ L ∧ v % h = c then w2 L v else 0 with hf
  have pt : ∀ L v L' v' : ℕ, (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then
      w2 L v * w2 L' v' else (0:ℝ)) = ∑ c ∈ range h, f c L v * f c L' v' := by
    intro L v L' v'
    rw [sum_eq_single (v % h)]
    · simp only [hf, dvd_sub_iff]
      by_cases a : h ∣ L <;> by_cases b : h ∣ L' <;> by_cases c : v % h = v' % h <;>
        simp [a, b, c, eq_comm]
    · intro c _ hc
      simp only [hf]
      by_cases a : h ∣ L ∧ v % h = c
      · exact absurd a.2.symm hc
      · rw [if_neg a, zero_mul]
    · intro hn; exact absurd (mem_range.mpr (Nat.mod_lt v (by omega))) hn
  have prodexp : ∀ c, Phi Y h c ^ 2 = ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
      f c L v * f c L' v' := by
    intro c; unfold Phi; rw [sq, sum_mul]
    refine sum_congr rfl fun L _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun L' _ => ?_
    rw [mul_sum]
  unfold Qh
  simp_rw [pt, prodexp]
  calc _ = ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ c ∈ range h, ∑ v' ∈ Vs Y,
        f c L v * f c L' v' :=
        sum_congr rfl fun L _ => sum_congr rfl fun v _ => sum_congr rfl fun L' _ => sum_comm
    _ = ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ c ∈ range h, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
        f c L v * f c L' v' :=
        sum_congr rfl fun L _ => sum_congr rfl fun v _ => sum_comm
    _ = ∑ L ∈ Ls Y, ∑ c ∈ range h, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
        f c L v * f c L' v' :=
        sum_congr rfl fun L _ => sum_comm
    _ = _ := sum_comm

theorem Phi_le {Y AL AV Gl Gv : ℝ} {h c : ℕ} (hc : c < h) (AL0 : 0 ≤ AL) (Gl0 : 0 ≤ Gl)
    (hbL : ∀ v ∈ Vs Y, (2*v-1).Prime →
      ∑ L ∈ (Ls Y).filter (fun L : ℕ => h ∣ L), lam (L-1) * lam (2*L-2*v-1) ≤ AL * Gl)
    (hbV : ∑ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h), lam (2*v-1) ≤ AV * Gv) :
    Phi Y h c ≤ (AV * Gv) * (AL * Gl) := by
  unfold Phi
  rw [sum_comm]
  calc _ = ∑ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h), lam (2*v-1) *
        ∑ L ∈ (Ls Y).filter (fun L : ℕ => h ∣ L), lam (L-1) * lam (2*L-2*v-1) := by
        rw [sum_filter]
        refine sum_congr rfl fun v _ => ?_
        rw [Nat.mod_eq_of_lt hc]
        split
        · rename_i hv
          rw [mul_sum, sum_filter]
          refine sum_congr rfl fun L _ => ?_
          by_cases hL : h ∣ L
          · rw [if_pos ⟨hL, hv⟩, if_pos hL]; unfold w2; ring
          · rw [if_neg (fun a => hL a.1), if_neg hL]
        · rename_i hv
          exact sum_eq_zero fun L _ => if_neg (fun a => hv a.2)
    _ ≤ ∑ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h), lam (2*v-1) * (AL * Gl) := by
        refine sum_le_sum fun v hv => ?_
        by_cases hp : (2*v-1).Prime
        · exact mul_le_mul_of_nonneg_left (hbL v (mem_filter.mp hv).1 hp) (lam_nonneg _)
        · have : lam (2*v-1) = 0 := by simp [lam, hp]
          rw [this, zero_mul, zero_mul]
    _ = (∑ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h), lam (2*v-1)) * (AL * Gl) :=
        (sum_mul ..).symm
    _ ≤ (AV * Gv) * (AL * Gl) := mul_le_mul_of_nonneg_right hbV (mul_nonneg AL0 Gl0)

/-- Weights are at most `(2 log Y)^3` in the box. -/
theorem w2_le_log {Y : ℝ} (hY : 16 ≤ Y) {L v : ℕ} (hL : L ∈ Ls Y) (hv : v ∈ Vs Y) :
    w2 L v ≤ (2 * log Y)^3 := by
  have Y0 : 0 < Y := by linarith
  obtain ⟨-, L1, L2, -⟩ := mem_filter.mp hL
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp hv
  have l16 : log (16*Y) ≤ 2 * log Y := by
    rw [log_mul (by norm_num) Y0.ne']
    have : log (16:ℝ) ≤ log Y := log_le_log (by norm_num) hY
    linarith
  have M1 : (1:ℝ) ≤ 16*Y := by linarith
  have a : lam (L-1) ≤ 2 * log Y := (lam_le M1 (by
    have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    linarith)).trans l16
  have b : lam (2*v-1) ≤ 2 * log Y := (lam_le M1 (by
    have : ((2*v-1:ℕ):ℝ) ≤ 2*v := by exact_mod_cast (show 2*v-1 ≤ 2*v by omega)
    linarith)).trans l16
  have c : lam (2*L-2*v-1) ≤ 2 * log Y := (lam_le M1 (by
    have : ((2*L-2*v-1:ℕ):ℝ) ≤ 2*L := by exact_mod_cast (show 2*L-2*v-1 ≤ 2*L by omega)
    linarith)).trans l16
  have l := lam_nonneg
  unfold w2
  calc lam (L-1) * lam (2*v-1) * lam (2*L-2*v-1) ≤ (2 * log Y) * (2 * log Y) * (2 * log Y) :=
        mul_le_mul (mul_le_mul a b (l _) (by linarith [l (L-1)])) c (l _)
          (by nlinarith [l (L-1)])
    _ = (2 * log Y)^3 := by ring

theorem fact4 (s t : Finset ℕ) (a : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (K : ℝ) :
    ∑ L ∈ s, ∑ v ∈ t, ∑ L' ∈ s, ∑ v' ∈ t, K * (a L * a L' * c v v') =
      K * ((∑ L ∈ s, a L) * (∑ L' ∈ s, a L') * ∑ v ∈ t, ∑ v' ∈ t, c v v') := by
  have rhs : K * ((∑ L ∈ s, a L) * (∑ L' ∈ s, a L') * ∑ v ∈ t, ∑ v' ∈ t, c v v') =
      ∑ L ∈ s, ∑ L' ∈ s, ∑ v ∈ t, ∑ v' ∈ t, K * (a L * a L' * c v v') := by
    rw [sum_mul_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun L _ => ?_
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun L' _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, mul_sum]
  rw [rhs]
  exact sum_congr rfl fun L _ => sum_comm

/-- Direct bound on `Q(h)`. -/
theorem Q_large {Y : ℝ} (hY : 16 ≤ Y) {h : ℕ} (hh : 1 ≤ h) :
    Qh Y h ≤ (2 * log Y)^6 * ((8 * Y / h)^2 * ((6*Y+1) * (6 * Y / h + 1))) := by
  have Y1 : 1 ≤ Y := by linarith
  set B := (2 * log Y)^3
  have B0 : 0 ≤ B := by
    have : 0 ≤ log Y := log_nonneg Y1; positivity
  unfold Qh
  have pt : ∀ L ∈ Ls Y, ∀ v ∈ Vs Y, ∀ L' ∈ Ls Y, ∀ v' ∈ Vs Y,
      (if h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then w2 L v * w2 L' v' else (0:ℝ)) ≤
      B * B * ((if h ∣ L then 1 else 0) * (if h ∣ L' then 1 else 0) *
        (if ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then 1 else 0)) := by
    intro L hL v hv L' hL' v' hv'
    by_cases a : h ∣ L ∧ h ∣ L' ∧ ((h:ℕ):ℤ) ∣ (v:ℤ) - v'
    · rw [if_pos a, if_pos a.1, if_pos a.2.1, if_pos a.2.2]
      simp only [mul_one]
      exact mul_le_mul (w2_le_log hY hL hv) (w2_le_log hY hL' hv') (w2_nonneg _ _) B0
    · rw [if_neg a]
      exact mul_nonneg (mul_nonneg B0 B0) (by
        repeat (first | apply mul_nonneg | exact ite_nonneg zero_le_one le_rfl))
  have cardL := card_mult Y Y1 h hh
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  calc _ ≤ ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
        B * B * ((if h ∣ L then (1:ℝ) else 0) * (if h ∣ L' then 1 else 0) *
          (if ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then 1 else 0)) :=
        sum_le_sum fun L hL => sum_le_sum fun v hv => sum_le_sum fun L' hL' =>
          sum_le_sum fun v' hv' => pt L hL v hv L' hL' v' hv'
    _ = B * B * ((∑ L ∈ Ls Y, (if h ∣ L then (1:ℝ) else 0)) *
          (∑ L' ∈ Ls Y, (if h ∣ L' then (1:ℝ) else 0)) *
          ∑ v ∈ Vs Y, ∑ v' ∈ Vs Y, (if ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then (1:ℝ) else 0)) := by
        exact fact4 _ _ _ _ _
    _ ≤ B * B * ((8 * Y / h) * (8 * Y / h) * ((6*Y+1) * (6 * Y / h + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg B0 B0)
        rw [sum_boole]
        have cv : ∑ v ∈ Vs Y, ∑ v' ∈ Vs Y, (if ((h:ℕ):ℤ) ∣ (v:ℤ) - v' then (1:ℝ) else 0) ≤
            (6*Y+1) * (6 * Y / h + 1) := by
          calc _ ≤ ∑ v ∈ Vs Y, (6 * Y / h + 1) := sum_le_sum fun v _ => by
                rw [sum_boole]; exact card_cong Y Y1 h hh v
            _ = (Vs Y).card * (6 * Y / h + 1) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (6*Y+1) * (6 * Y / h + 1) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have : (Vs Y).card ≤ ⌊6*Y⌋₊ + 1 :=
                  (card_le_card (filter_subset _ _)).trans (by simp)
                have h2 : (⌊6*Y⌋₊:ℝ) ≤ 6*Y := Nat.floor_le (by linarith)
                have : ((Vs Y).card : ℝ) ≤ ⌊6*Y⌋₊ + 1 := by exact_mod_cast this
                linarith
        have c0 : (0:ℝ) ≤ ((Ls Y).filter (fun L : ℕ => h ∣ L)).card := by positivity
        have cc : (((Ls Y).filter (fun L : ℕ => h ∣ L)).card : ℝ) *
            ((Ls Y).filter (fun L : ℕ => h ∣ L)).card ≤ (8 * Y / h) * (8 * Y / h) :=
          mul_le_mul cardL cardL c0 (by positivity)
        exact mul_le_mul cc cv (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          ite_nonneg zero_le_one le_rfl) (by positivity)
    _ = (2 * log Y)^6 * ((8 * Y / h)^2 * ((6*Y+1) * (6 * Y / h + 1))) := by ring

theorem Phi_nonneg (Y : ℝ) (h c : ℕ) : 0 ≤ Phi Y h c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (w2_nonneg _ _) le_rfl

theorem quarter (h : ℝ) (h0 : 0 < h) :
    h ^ (1/4:ℝ) / (h * √h) = 1 / (h * h ^ (1/4:ℝ)) := by
  have e : √h = h ^ (1/4:ℝ) * h ^ (1/4:ℝ) := by
    rw [← rpow_add h0, sqrt_eq_rpow]; norm_num
  have q0 : 0 < h ^ (1/4:ℝ) := rpow_pos_of_pos h0 _
  rw [e]; field_simp

/-- Small `h`: `h^(3/2) Q(h) <= A^2 C Y^4 / h^(5/4)`. -/
theorem small_h {Y AL AV CG : ℝ} {κL κV : ℕ} (hY : 1 ≤ Y) (AL0 : 0 ≤ AL) (AV0 : 0 ≤ AV)
    {h : ℕ} (hh : 1 ≤ h)
    (hbL : ∀ v ∈ Vs Y, (2*v-1).Prime →
      ∑ L ∈ (Ls Y).filter (fun L : ℕ => h ∣ L), lam (L-1) * lam (2*L-2*v-1) ≤
        AL * (Y / h) * Gz h ^ κL)
    (hbV : ∀ c : ℕ, ∑ v ∈ (Vs Y).filter (fun v : ℕ => v % h = c % h), lam (2*v-1) ≤
        AV * (Y / h) * Gz h ^ κV)
    (hG : Gz h ^ (2*(κL+κV)) ≤ CG * (h:ℝ) ^ (1/4:ℝ)) :
    (h * √h) * Qh Y h ≤ (AV * AL)^2 * CG * Y^4 * (1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ))) := by
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have G0 : 0 ≤ Gz h := Gz_nonneg _
  set M := (AV * (Y / h) * Gz h ^ κV) * (AL * (Y / h) * Gz h ^ κL)
  have M0 : 0 ≤ M := by unfold M; have : 0 ≤ Y / h := by positivity
                        positivity
  have Qb : Qh Y h ≤ h * M^2 := by
    rw [Q_eq Y h hh]
    calc ∑ c ∈ range h, Phi Y h c ^ 2 ≤ ∑ c ∈ range h, M^2 := by
          refine sum_le_sum fun c hc => ?_
          have := Phi_le (Y := Y) (AL := AL) (AV := AV) (Gl := Y / h * Gz h ^ κL)
            (Gv := Y / h * Gz h ^ κV) (mem_range.mp hc) AL0 (by positivity)
            (fun v hv hp => by have := hbL v hv hp; linarith [this.trans_eq (by ring :
              AL * (Y / h) * Gz h ^ κL = AL * (Y / h * Gz h ^ κL))])
            (by have := hbV c; linarith [this.trans_eq (by ring :
              AV * (Y / h) * Gz h ^ κV = AV * (Y / h * Gz h ^ κV))])
          have e : AV * (Y / h * Gz h ^ κV) * (AL * (Y / h * Gz h ^ κL)) = M := by unfold M; ring
          rw [e] at this
          exact pow_le_pow_left₀ (Phi_nonneg _ _ _) this 2
      _ = h * M^2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have e : (h * √h) * (h * M^2) =
      (AV * AL)^2 * Y^4 * (Gz h ^ (2*(κL+κV)) / ((h:ℝ) * √h)) := by
    have s0 : 0 < √(h:ℝ) := sqrt_pos.mpr h0
    have ss : √(h:ℝ) * √h = h := mul_self_sqrt h0.le
    rw [mul_div_assoc', eq_div_iff (by positivity)]
    have t1 : (h * √(h:ℝ)) * (h * M^2) * (h * √h) = (h:ℝ)^3 * (√h * √h) * M^2 := by ring
    rw [t1, ss]
    unfold M; field_simp; rw [pow_mul]; ring
  calc (h * √h) * Qh Y h ≤ (h * √h) * (h * M^2) :=
        mul_le_mul_of_nonneg_left Qb (by positivity)
    _ = (AV * AL)^2 * Y^4 * (Gz h ^ (2*(κL+κV)) / ((h:ℝ) * √h)) := e
    _ ≤ (AV * AL)^2 * Y^4 * (CG * (h:ℝ) ^ (1/4:ℝ) / ((h:ℝ) * √h)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hG (by positivity)
    _ = (AV * AL)^2 * CG * Y^4 * (1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ))) := by
        rw [mul_div_assoc, quarter _ h0]; ring

theorem large_h {Y : ℝ} (hY : 16 ≤ Y) {h : ℕ} (hh : 1 ≤ h) (h8 : (h:ℝ) ≤ 8 * Y) :
    (h * √h) * Qh Y h ≤ (2 * log Y)^6 * 6272 * Y^4 * (1 / ((h:ℝ) * √h)) := by
  have h0 : (0:ℝ) < h := by exact_mod_cast hh
  have Y0 : 0 < Y := by linarith
  have q := Q_large hY hh
  have B0 : 0 ≤ (2 * log Y)^6 := by positivity
  have a1 : 6*Y+1 ≤ 7*Y := by linarith
  have a2 : 6 * Y / h + 1 ≤ 14 * Y / h := by
    rw [div_add_one h0.ne', div_le_div_iff_of_pos_right h0]; linarith
  have qb : Qh Y h ≤ (2 * log Y)^6 * (6272 * Y^4 / h^3) := by
    refine q.trans (mul_le_mul_of_nonneg_left ?_ B0)
    calc (8 * Y / h)^2 * ((6*Y+1) * (6 * Y / h + 1)) ≤ (8 * Y / h)^2 * ((7*Y) * (14 * Y / h)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = 6272 * Y^4 / h^3 := by field_simp; ring
  have s0 : 0 < √(h:ℝ) := sqrt_pos.mpr h0
  have ss : √(h:ℝ) * √h = h := mul_self_sqrt h0.le
  calc (h * √h) * Qh Y h ≤ (h * √h) * ((2 * log Y)^6 * (6272 * Y^4 / h^3)) :=
        mul_le_mul_of_nonneg_left qb (by positivity)
    _ = (2 * log Y)^6 * 6272 * Y^4 * (1 / ((h:ℝ) * √h)) := by
        field_simp
        rw [sq_sqrt h0.le]

/-- The first Holder integral from Young's Lemma 5.2. -/
theorem holderI1 (h52 : YoungLemma52) : HolderI1 := by
  obtain ⟨AL, κL, hAL, eL⟩ := blockLm h52
  obtain ⟨AV, κV, hAV, eV⟩ := blockVm h52
  obtain ⟨CG, hCG, hG⟩ := G_pow_le (2*(κL+κV))
  refine ⟨5 * ((AV * AL)^2 * CG) + 1, by positivity, ?_⟩
  set K : ℝ := 2 * 12544 * 64 * 10^6
  have pl := Recip.polylog_le 6 (K := K) (by positivity)
  have tY : Tendsto (fun X => Yof X ^ (1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_Yof
  filter_upwards [eL, eV, tendsto_Yof.eventually (eventually_ge_atTop 16), tY.eventually pl,
    tY.eventually (eventually_ge_atTop 4)] with X eL eV Y16 pl t4
  set Y := Yof X
  set t := Y ^ (1/10:ℝ)
  have Y0 : 0 < Y := by linarith
  have Y1 : 1 ≤ Y := by linarith
  set N := ⌊8*Y⌋₊
  set H := ⌊t⌋₊
  have H1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have Ht : (H:ℝ) ≤ t := Nat.floor_le (by linarith)
  have tH : t / 2 ≤ H := by
    have := Nat.lt_floor_add_one t; linarith
  have t5 : t ≤ Y ^ (1/5:ℝ) := rpow_le_rpow_of_exponent_le Y1 (by norm_num)
  -- the per-h bound
  have per : ∀ h ∈ Icc 1 N, (h * √h) * Qh Y h ≤
      (AV * AL)^2 * CG * Y^4 * (1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ))) +
      (2 * log Y)^6 * 6272 * Y^4 * (if H < h then 1 / ((h:ℝ) * √h) else 0) := by
    intro h hh
    obtain ⟨h1, hN⟩ := mem_Icc.mp hh
    have h0 : (0:ℝ) < h := by exact_mod_cast h1
    have Qn : 0 ≤ (h * √h) * Qh Y h := mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        ite_nonneg (ww_nonneg _ _ _ _) le_rfl)
    have a0 : 0 ≤ (AV * AL)^2 * CG * Y^4 * (1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ))) := by positivity
    have b0 : 0 ≤ (2 * log Y)^6 * 6272 * Y^4 * (if H < h then 1 / ((h:ℝ) * √h) else 0) :=
      mul_nonneg (by positivity) (ite_nonneg (by positivity) le_rfl)
    by_cases hH : H < h
    · rw [if_pos hH]
      have h8 : (h:ℝ) ≤ 8 * Y := (Nat.cast_le.mpr hN).trans (Nat.floor_le (by linarith))
      linarith [large_h Y16 h1 h8]
    · rw [if_neg hH]
      have hh5 : (h:ℝ) ≤ Y ^ (1/5:ℝ) := by
        have : (h:ℝ) ≤ H := by exact_mod_cast (not_lt.mp hH)
        linarith
      have sm := small_h (κL := κL) (κV := κV) (CG := CG) Y1 hAL.le hAV.le h1
        (fun v hv hp => eL v hv hp h h1 hh5) (fun c => eV h h1 hh5 c) (hG h h1)
      linarith
  have I := I1_le_Q Y Y1
  have S1 := sum54 N
  have S2 : ∑ h ∈ Icc 1 N, (if H < h then 1 / ((h:ℝ) * √h) else 0) ≤ 2 / √(H:ℝ) := by
    rw [← sum_filter]
    have e : (Icc 1 N).filter (fun h => H < h) ⊆ Icc (H+1) N := by
      intro h hh; obtain ⟨h1, h2⟩ := mem_filter.mp hh
      exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp h1).2⟩
    exact (sum_le_sum_of_subset_of_nonneg e fun _ _ _ => by positivity).trans (tail32 H N H1)
  -- the log condition
  have lt : log t = log Y / 10 := by
    unfold t; rw [log_rpow Y0]; ring
  have small : (2 * log Y)^6 * 12544 ≤ √(H:ℝ) := by
    have h1 : K * log t ^ 6 ≤ √t := pl
    rw [lt] at h1
    have h2 : √t / 2 ≤ √(H:ℝ) := by
      have : √(t/2) ≤ √(H:ℝ) := sqrt_le_sqrt tH
      have e : √(t/2) = √t / √2 := by rw [sqrt_div (by linarith)]
      have s2 : √(2:ℝ) ≤ 2 := by
        rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]]
        exact sqrt_le_sqrt (by norm_num)
      have st : 0 ≤ √t := sqrt_nonneg _
      have : √t / 2 ≤ √t / √2 := div_le_div_of_nonneg_left st (by positivity) s2
      linarith
    have : (2 * log Y)^6 * 12544 = K / 2 * (log Y / 10)^6 := by unfold K; ring
    rw [this]; linarith
  have sH : 0 < √(H:ℝ) := sqrt_pos.mpr (by exact_mod_cast H1)
  calc _ ≤ ∑ h ∈ Icc 1 N, (h * √h) * Qh Y h := I
    _ ≤ ∑ h ∈ Icc 1 N, ((AV * AL)^2 * CG * Y^4 * (1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ))) +
        (2 * log Y)^6 * 6272 * Y^4 * (if H < h then 1 / ((h:ℝ) * √h) else 0)) := sum_le_sum per
    _ = (AV * AL)^2 * CG * Y^4 * ∑ h ∈ Icc 1 N, (1 / ((h:ℝ) * (h:ℝ) ^ (1/4:ℝ))) +
        (2 * log Y)^6 * 6272 * Y^4 * ∑ h ∈ Icc 1 N, (if H < h then 1 / ((h:ℝ) * √h) else 0) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ (AV * AL)^2 * CG * Y^4 * 5 + (2 * log Y)^6 * 6272 * Y^4 * (2 / √(H:ℝ)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left S1 (by positivity)
        · exact mul_le_mul_of_nonneg_left S2 (by positivity)
    _ ≤ (5 * ((AV * AL)^2 * CG) + 1) * Y^4 := by
        have : (2 * log Y)^6 * 6272 * Y^4 * (2 / √(H:ℝ)) ≤ Y^4 := by
          rw [show (2 * log Y)^6 * 6272 * Y^4 * (2 / √(H:ℝ)) =
            ((2 * log Y)^6 * 12544) / √(H:ℝ) * Y^4 by ring]
          have : ((2 * log Y)^6 * 12544) / √(H:ℝ) ≤ 1 := by rw [div_le_one sH]; exact small
          nlinarith [pow_pos Y0 4]
        nlinarith

end Young.Review
