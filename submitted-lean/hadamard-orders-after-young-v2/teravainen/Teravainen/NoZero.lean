import Teravainen.Cubes
import WithBV.Review.Lemma1.Slots
import Main

/-! T Section 1. GRH removes the exceptional term at every cutoff. -/

open Review.Lemma1 Real ArithmeticFunction
noncomputable section
namespace Teravainen

def level : Real := Real.log 2 / 4

theorem level_pos : 0 < level := by
  unfold level
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem no_zero {w : Real} (hw : 2 <= w) : Not (Nonempty (SiegelZero level w)) := by
  intro h
  cases h with | intro z =>
  cases z with | mk q nz chi prim _ _ b hb hz =>
  have := nz
  have ht : 1 / 2 < b := by
    have hl : 0 < Real.log w := Real.log_pos (by linarith)
    have hm := Real.log_le_log (by norm_num) hw
    have hq : level / Real.log w <= 1 / 4 := by
      unfold level
      field_simp
      linarith
    linarith
  by_cases hchi : chi = 1
  next =>
    unfold DirichletCharacter.IsPrimitive at prim
    rw [hchi, DirichletCharacter.conductor_one] at prim
    subst q
    rw [DirichletCharacter.LFunction_modOne_eq] at hz
    by_cases e : (b : Complex) = 1
    next =>
      rw [e] at hz
      exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
    next =>
      apply LFunction_ne_zero_of_half_lt_re 1 chi b (by simpa using ht) (Or.inr e)
      rwa [DirichletCharacter.LFunction_modOne_eq]
  next =>
    exact LFunction_ne_zero_of_half_lt_re q chi b (by simpa using ht) (Or.inl hchi) hz

theorem siegel_eq {w : Real} (hw : 2 <= w) (n : Nat) :
    siegelModel level w n = (cramer w n : Complex) := by
  simp [siegelModel, no_zero hw]

theorem diff_eq {w : Real} (hw : 2 <= w) {n : Int} (hn : 0 < n) :
    diffT level w n = complexify (delta w) n := by
  simp [diffT, hn, siegel_eq hw, complexify, delta, model]

theorem norm_diff_eq (k : Nat) {X H w : Real} (hX : 0 <= X) (hw : 2 <= w) :
    normI k X H (diffT level w) = normI k X H (complexify (delta w)) := by
  have hfun : (fun n => diffT level w n * ind X H n) =
      (fun n => complexify (delta w) n * ind X H n) := by
    funext n
    unfold ind
    split
    next h => rw [diff_eq hw (by exact_mod_cast hX.trans_lt h.1)]
    next => simp
  rw [normI, normI, hfun]

theorem cutoff_mono {X Y : Real} (hX : 1 <= X) (hXY : X <= Y) :
    cutoff X <= cutoff Y := by
  exact exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg hX)
    (Real.log_le_log (by linarith) hXY) (by norm_num))

theorem abs_delta_le {w U : Real} {n : Int} (hw : w <= cutoff U)
    (hn : 0 < n) (hu : (n : Real) <= 2 * U) :
    |delta w n| <= Real.log (2 * U) + (Pw (cutoff U) : Real) := by
  have n0 : 0 < n.toNat := by omega
  have nl : (n.toNat : Real) <= 2 * U := by
    rwa [show (n.toNat : Real) = n by exact_mod_cast Int.toNat_of_nonneg hn.le]
  have b : cramer w n.toNat <= (Pw (cutoff U) : Real) := by
    unfold cramer
    split
    next =>
      have h : 1 <= ((Pw w).totient : Real) := by
        exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
      refine (div_le_self (by positivity) h).trans ?_
      exact_mod_cast primorial_mono (Nat.floor_mono hw)
    next => positivity
  unfold delta model
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (cramer_nonneg _ _)]
  exact add_le_add (vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast n0) nl)) b

end Teravainen
