import TeraSieve.Brun

/-! Choose a depth that retains the exponential remainder of
arXiv:2610.03707v2, Lemma 6.2, equation (6.9). -/

open Young.FM Real
noncomputable section
namespace Teravainen.Sieve

def depth (L : Real) := Nat.floor (2 * L^8)

def threshold (k m : Nat) : Real := 20 * ((m : Real) + k + 10)

variable {k m : Nat} {L X : Real}

lemma threshold_one (k m : Nat) : 1 <= threshold k m := by
  unfold threshold
  linarith [show 0 <= (k : Real) by positivity, show 0 <= (m : Real) by positivity]

lemma factorial_est (s : Real) (hs : 0 <= s) (n : Nat) (hn : 0 < n)
    (h : s * exp 2 <= n) :
    s ^ n / (n.factorial : Real) <= exp (-(n : Real)) := by
  have hn' : (0 : Real) < n := by exact_mod_cast hn
  have hf := factorial_ge n
  have hf' : 0 < (n : Real)^n / exp n := by positivity
  have he : s * exp 1 / n <= exp (-1) := by
    have ha := mul_le_mul_of_nonneg_left h (exp_pos (-1)).le
    rw [mul_left_comm, <- exp_add, show (-1 : Real) + 2 = 1 by norm_num] at ha
    apply le_of_mul_le_mul_right _ hn'
    convert ha using 1
    field_simp
  calc
    _ <= s ^ n / ((n : Real)^n / exp n) := by gcongr
    _ = (s * exp 1 / n) ^ n := pow_div_aux s n hn
    _ <= exp (-1) ^ n := by gcongr
    _ = _ := by rw [<- exp_natCast_mul, mul_neg_one]

lemma tail_est (hL : threshold k m <= L) :
    exp L ^ m * tail ((m : Real) * (1 + log (exp L))) (depth L) <= exp (-(L^8)) := by
  have h1 := (threshold_one k m).trans hL
  have h0 : 0 <= L := by linarith
  have hm : 0 <= (m : Real) := Nat.cast_nonneg _
  have hK : 2 * L^8 <= ((depth L + 1 : Nat) : Real) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h8 : 16 * m * L <= L^8 := by
    have ha : 16 * (m : Real) <= L := by
      unfold threshold at hL
      linarith [show 0 <= (k : Real) by positivity]
    calc
      _ <= L * L := by gcongr
      _ = L^2 := (sq L).symm
      _ <= _ := by gcongr; norm_num
  let s := (m : Real) * (1 + L)
  have hs : s <= 2 * m * L := by unfold s; nlinarith
  have hs0 : 0 <= s := by unfold s; positivity
  have hn : s * exp 2 <= ((depth L + 1 : Nat) : Real) := by
    have hle : s * exp 2 <= s * 8 :=
      mul_le_mul_of_nonneg_left (by linarith [exp_two_lt]) hs0
    linarith [show 0 <= L^8 by positivity]
  rw [log_exp, tail, <- exp_natCast_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (factorial_est s hs0 (depth L + 1) (by omega) hn)
      (exp_pos s).le) (exp_pos _).le).trans ?_
  rw [<- exp_add, <- exp_add]
  exact exp_le_exp.mpr (by linarith [mul_nonneg hm h0])

lemma depth_log_est (hL : threshold k m <= L) :
    (m : Real)*L + (depth L + 2 : Real) + ((k : Real)+3)*(depth L + 1 : Real)*L +
      L^8 <= L^10 / 2 := by
  have h1 := (threshold_one k m).trans hL
  have h0 : 0 < L := by linarith
  have ha : 1 <= L^8 := by simpa using (show (1 : Real)^8 <= L^8 by gcongr)
  have hb : L^8 <= L^9 := by gcongr; norm_num
  have hc : L <= L^9 := by calc
    L = L^1 := by ring
    _ <= _ := by gcongr; norm_num
  have hK : (depth L : Real) <= 2 * L^8 := Nat.floor_le (by positivity)
  have hd : (depth L : Real) + 1 <= 3 * L^8 := by linarith
  have he : (depth L : Real) + 2 <= 4 * L^9 := by linarith
  have hbnd : (m : Real) + 4 + ((k : Real)+3)*3 + 1 <= L / 2 := by
    unfold threshold at hL
    linarith [show 0 <= (k : Real) by positivity, show 0 <= (m : Real) by positivity]
  calc
    _ <= (m : Real) * L^9 + 4*L^9 + ((k : Real)+3)*(3*L^8)*L + L^9 := by gcongr
    _ = ((m : Real) + 4 + ((k : Real)+3)*3 + 1) * L^9 := by ring
    _ <= L/2 * L^9 := by gcongr
    _ = _ := by ring

lemma depth_est (hL : threshold k m <= L) {N : Nat} (hN : exp (L^10 / 2) <= N) :
    exp L ^ m * (((depth L : Real) + 2) * exp L ^ ((k + 3)*(depth L + 1))) <=
      exp (-(L^8)) * N := by
  have h : (depth L : Real) + 2 <= exp (depth L + 2 : Real) := by
    linarith [add_one_le_exp (depth L + 2 : Real)]
  calc
    _ <= exp L ^ m * (exp (depth L + 2 : Real) * exp L ^ ((k + 3)*(depth L + 1))) := by
      gcongr
    _ <= exp (-(L^8)) * exp (L^10/2) := by
      rw [<- exp_natCast_mul, <- exp_natCast_mul, <- exp_add, <- exp_add, <- exp_add]
      apply exp_le_exp.mpr
      push_cast
      linarith [depth_log_est hL]
    _ <= _ := by gcongr

def rootLog (X : Real) : Real := Real.log X ^ (1 / 10 : Real)

def start (k m : Nat) : Real := max 3 (exp (threshold k m ^ 10))

lemma root_pow (hX : 1 <= X) : rootLog X ^ 10 = log X := by
  rw [rootLog, <- rpow_mul_natCast (log_nonneg hX)]
  norm_num

lemma error_pow (hX : 1 <= X) : rootLog X ^ 8 = log X ^ (4 / 5 : Real) := by
  rw [rootLog, <- rpow_mul_natCast (log_nonneg hX)]
  congr 1
  norm_num

lemma start_three (k m : Nat) : 3 <= start k m := le_max_left _ _

lemma ge_threshold (hX : start k m <= X) : threshold k m <= rootLog X := by
  have h1 : 1 <= X := by linarith [(start_three k m).trans hX]
  have h := log_le_log (exp_pos _) ((le_max_right _ _).trans hX)
  rw [log_exp, <- root_pow h1] at h
  have h0 : 0 <= rootLog X := rpow_nonneg (log_nonneg h1) _
  by_contra! he
  have : rootLog X ^ 10 < threshold k m ^ 10 := by gcongr
  exact this.not_ge h

lemma length_ge {e : Real} (he : 0 < e) (hX : 1 <= X) {N : Nat}
    (hN : X ^ (1/2 + e) <= (N : Real)) : exp (rootLog X ^ 10 / 2) <= N := by
  rw [root_pow hX]
  apply le_trans _ hN
  rw [rpow_def_of_pos (by linarith : 0 < X)]
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (log_nonneg hX) he.le]

end Teravainen.Sieve
