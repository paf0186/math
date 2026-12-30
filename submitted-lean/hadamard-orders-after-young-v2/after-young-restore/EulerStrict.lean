import WithBV.Sharp.ReviewEuler

/-! Strict bounds in 2612.09452, Appendix A, item D, row 9. -/

namespace ReviewEuler

open Finset

theorem E26_strict (N : Nat) : ((Icc 5 N).filter Nat.Prime).prod f26 < 16 / 5 :=
  lt_of_le_of_lt (assemble f26 7 (31492 / 10000) (319 / 100) (by norm_num)
    (by norm_num) one_le_f26 f26_le (by rw [filter_prime]; exact partial26)
    (by norm_num) N) (by norm_num)

theorem E12_strict (N : Nat) : ((Icc 5 N).filter Nat.Prime).prod f12 < 131 / 100 :=
  lt_of_le_of_lt (assemble f12 3 (12986 / 10000) (1305 / 1000) (by norm_num)
    (by norm_num) one_le_f12 (fun n hn => f12_le n (by omega))
    (by rw [filter_prime]; exact partial12) (by norm_num) N) (by norm_num)

theorem H_strict (N : Nat) : 9 / 8 * ((Icc 5 N).filter Nat.Prime).prod fH < 4 := by
  have := assemble fH 2 (33803 / 10000) (7 / 2) (by norm_num) (by norm_num)
    one_le_fH fH_le (by rw [filter_prime]; exact partialH) (by norm_num) N
  linarith

end ReviewEuler
