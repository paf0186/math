/- Source: claude-lean-analytic, Young/Explicit3/ArcApprox.lean. -/
/-
Explicit major-arc approximations from `BMOR12`: the sharp prime sum `S L` and the sums `F`
over primes `≡ 1 (mod 4)` in an interval, near `a/q`.
-/
import WithBV.Explicit3.BMOR
import WithBV.Explicit3.Weights

open Real Complex Finset
open RHDirect.Vinogradov RHDirect.Vinogradov.Explicit Young.Explicit3.RM

namespace Young.Explicit3

noncomputable section

/-- `S L` near `a/q`, from `BMOR12`: error `10 T² (2 + 2 EB L X₀)`. -/
theorem S_approx_bmor (hB : BMOR12) {L q a : ℕ} {β T X0 : ℝ} (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) (T1 : 1 ≤ T) (qT : (q : ℝ) ≤ T) (βT : L * |β| ≤ T)
    (hX : x0 q ≤ X0) (hX4 : x0 4 ≤ X0) (hL : 2 ≤ L) :
    ‖S L ((a : ℝ) / (q : ℝ) + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * v L β‖ ≤
      10 * T ^ 2 * (2 + 2 * EB L X0) := by
  have E0 : 0 ≤ EB L X0 := EB_nonneg (le_trans (x0_pos 4).le hX4)
  have := S_approx_of_err (by omega) ha T1 qT βT (by linarith : (0 : ℝ) ≤ 2 * EB L X0 + 1)
    (theta_err_all hB hq hX hX4 hL)
  rw [show (1 : ℝ) + (2 * EB L X0 + 1) = 2 + 2 * EB L X0 by ring] at this
  exact this

/-- `F lo hi` near `a/q`, from `BMOR12`: error `2 · 10 T² (2 + 2E)`, with `4q ≤ T`. -/
theorem F_approx_bmor (hB : BMOR12) {lo hi q a : ℕ} {β T X0 E : ℝ} (hlh : lo ≤ hi)
    (hq : 1 ≤ q) (T1 : 1 ≤ T) (qT : 4 * (q : ℝ) ≤ T) (βT : hi * |β| ≤ T)
    (hX : ∀ q', 1 ≤ q' → q' ≤ 4 * q → x0 q' ≤ X0) (hX4 : x0 4 ≤ X0) (hlo : 2 ≤ lo)
    (hE : EB lo X0 ≤ E ∧ EB hi X0 ≤ E) :
    ‖Young.Linear.F lo hi ((a : ℝ) / q + β) - Young.Linear.kappa a q * Young.Linear.V lo hi β‖ ≤
      2 * (10 * T ^ 2 * (2 + 2 * E)) := by
  have hq0 : q ≠ 0 := by omega
  rw [← Young.Linear.v_sub_v hlh]
  refine Young.Linear.F_major hlh hq0 β _ fun j _ L hL => ?_
  have qj1 : 1 ≤ Young.Linear.qj a q j := Nat.one_le_iff_ne_zero.mpr (Young.Linear.qj_ne_zero hq0 j)
  have qj4 : Young.Linear.qj a q j ≤ 4 * q := Young.Linear.qj_le j
  have qjT : (Young.Linear.qj a q j : ℝ) ≤ T := by
    have : (Young.Linear.qj a q j : ℝ) ≤ 4 * q := by exact_mod_cast qj4
    linarith
  have hLs : L = lo ∨ L = hi := by simpa using hL
  have Lhi : L ≤ hi := by rcases hLs with rfl | rfl <;> omega
  have βL : (L : ℝ) * |β| ≤ T := by
    have : (L : ℝ) ≤ hi := by exact_mod_cast Lhi
    nlinarith [abs_nonneg β]
  have h := S_approx_bmor hB qj1 (Young.Linear.aj_coprime hq0 j) T1 qjT βL (hX _ qj1 qj4) hX4
    (by rcases hLs with rfl | rfl <;> omega)
  have hEL : EB L X0 ≤ E := by rcases hLs with rfl | rfl; exacts [hE.1, hE.2]
  refine h.trans ?_
  have : 0 ≤ 10 * T ^ 2 := by positivity
  nlinarith

/-- `F lo hi (2(a/q + β))` near `a/q`, through `2a/q = a₂/q₂`. -/
theorem F2_approx_bmor (hB : BMOR12) {lo hi q a : ℕ} {β T X0 E : ℝ} (hlh : lo ≤ hi)
    (hq : 1 ≤ q) (T1 : 1 ≤ T) (qT : 4 * (q : ℝ) ≤ T) (βT : hi * |2 * β| ≤ T)
    (hX : ∀ q', 1 ≤ q' → q' ≤ 4 * q → x0 q' ≤ X0) (hX4 : x0 4 ≤ X0) (hlo : 2 ≤ lo)
    (hE : EB lo X0 ≤ E ∧ EB hi X0 ≤ E) :
    ‖Young.Linear.F lo hi (2 * ((a : ℝ) / q + β)) -
        Young.Linear.kappa2 a q * Young.Linear.V lo hi (2 * β)‖ ≤
      2 * (10 * T ^ 2 * (2 + 2 * E)) := by
  have hq0 : q ≠ 0 := by omega
  have q2_1 : 1 ≤ Young.Linear.q2 a q := Nat.one_le_iff_ne_zero.mpr (Young.Linear.q2_ne_zero hq0)
  have q2q : Young.Linear.q2 a q ≤ q := Young.Linear.q2_le
  rw [show 2 * ((a : ℝ) / q + β) = (Young.Linear.a2 a q : ℝ) / Young.Linear.q2 a q + 2 * β by
    rw [Young.Linear.a2_div_q2 hq0]; ring]
  unfold Young.Linear.kappa2
  refine F_approx_bmor hB hlh q2_1 T1 ?_ βT (fun q' h1 h2 => hX q' h1 (by omega)) hX4 hlo hE
  have : (Young.Linear.q2 a q : ℝ) ≤ q := by exact_mod_cast q2q
  linarith

end

end Young.Explicit3
