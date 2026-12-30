import PrimeOrders.Grid

open Finset Filter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders

structure Stage where
  q : Nat
  h : Nat
  Y : Real

structure Sized (X : Nat) (s : Stage) : Prop where
  dy : Dyadic s.q
  qx : s.q <= X
  small : s.q <= Real.log X
  hp : 0 < s.h
  short : 100*s.h^2 <= X
  lower : 10*(s.h : Real) <= s.Y
  upper : s.Y <= s.h * Real.log X ^ 5
  scale : s.Y^10 <= X

def Admissible (a : Nat -> Stage) : Prop :=
  forall k : Nat, Filter.Eventually (fun X : Nat =>
    And (Sized X (a X)) (Real.log X ^ k <= (a X).h)) atTop

/-- The sliding estimate restricted to one choice of scale per cofactor interval. -/
def OnGrid (a : Nat -> Stage) : Prop :=
  Exists fun k : Nat => Exists fun C : Real => And (0 < C)
    (Filter.Eventually (fun X : Nat =>
      GridSI X (a X).q (a X).h (C * Real.log X ^ k)) atTop)

theorem onGrid {a : Nat -> Stage} (s : SI) (ad : Admissible a) : OnGrid a := by
  refine s.elim fun C hc => Exists.intro 7 (Exists.intro C (And.intro hc.1 ?_))
  filter_upwards [ad 0, hc.2] with X h hs
  have r := h.1
  have qp : 0 < (a X).q := r.dy.elim fun k eq => by rw [eq]; positivity
  let _ : NeZero (a X).q := NeZero.of_pos qp
  exact restrictStarts (hs _ r.dy r.qx _ r.hp r.short)

theorem grid_budget {X : Nat} {s : Stage} {C e : Real} {k : Nat}
    (r : Sized X s) (long : Real.log X ^ (k+9) <= s.h)
    (big : 16 <= Real.log X) (cp : 0 < C) (ep : 0 < e)
    (rate : 16*C/e <= Real.log X)
    (bound : GridSI X s.q s.h (C*Real.log X ^ k)) :
    ((weak X s.q s.h).card : Real) <= e*X := by
  let z := Real.log X
  let L := Nat.ceil (z^(k+4))
  have z1 : 1 <= z := by unfold z; linarith
  have zp : 0 < z := by linarith
  have hp := r.hp
  have xp : 0 < X := (by have := r.short; nlinarith)
  have qp : 0 < s.q := r.dy.elim fun j eq => by rw [eq]; positivity
  have tp := Nat.totient_pos.mpr qp
  have t : (s.q.totient : Real) <= z :=
    (Nat.cast_le.mpr (Nat.totient_le _)).trans r.small
  have q : (s.q : Real) <= z := r.small
  have lo : z^(k+4) <= L := Nat.le_ceil _
  have lp : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have cap : (L : Real) <= 2*z^(k+4) := by
    have le : (L : Real) < z^(k+4)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [show 1 <= z^(k+4) by simpa using (show z^0 <= z^(k+4) by gcongr; omega)]
  have pow : 16*z^(k+6) <= (s.h : Real) := by
    calc
      _ <= z * z^(k+6) := mul_le_mul_of_nonneg_right big (by positivity)
      _ = z^(k+7) := by ring
      _ <= z^(k+9) := by gcongr; omega
      _ <= _ := long
  have lh : L <= s.h := by
    have : z^(k+4) <= z^(k+6) := by gcongr; omega
    have b : (L : Real) <= s.h := by linarith [show 0 <= z^(k+4) by positivity]
    exact_mod_cast b
  have lg : Real.log (4*X : Nat) <= 2*z := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    unfold z
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 4)]
  have room : L*Real.log (4*X : Nat) <= (s.h : Real)/Nat.totient s.q/4 := by
    have lg0 : 0 <= Real.log (4*X : Nat) :=
      Real.log_nonneg (by exact_mod_cast (show 1 <= 4*X by omega))
    field_simp
    calc
      _ <= (2*z^(k+4)) * (2*z) * z * 4 := by gcongr
      _ = 16*z^(k+6) := by ring
      _ <= _ := pow
  have saving : 16*(s.q : Real)*(s.q.totient : Real)^2*(C*z^k) <= e*L := by
    calc
      _ <= 16*z*z^2*(C*z^k) := by gcongr
      _ = (16*C) * z^(k+3) := by ring
      _ <= (z*e) * z^(k+3) := mul_le_mul_of_nonneg_right
        (by change 16*C/e <= z at rate; field_simp at rate; linarith) (by positivity)
      _ = e*z^(k+4) := by ring
      _ <= _ := mul_le_mul_of_nonneg_left lo ep.le
  exact weak_count r.dy hp (by have := r.short; nlinarith) lp lh room
    (by positivity) saving bound

theorem fewWeak {a : Nat -> Stage} (s : OnGrid a) (ad : Admissible a) (e : Real)
    (ep : 0 < e) : Filter.Eventually (fun X : Nat =>
      ((weak X (a X).q (a X).h).card : Real) <= e*X) atTop := by
  refine s.elim fun k h => h.elim fun C hc => ?_
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [ad (k+9), hc.2, inf.eventually (eventually_ge_atTop 16),
    inf.eventually (eventually_ge_atTop (16*C/e))] with X data bound big rate
  exact grid_budget data.1 data.2 big hc.1 ep rate bound

end Young.PrimeOrders
