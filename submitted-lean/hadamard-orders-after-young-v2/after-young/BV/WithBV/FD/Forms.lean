/- Source: claude-review-four, Young/FD/Forms.lean. -/
import WithBV.FM.Forms18

/-!
# Left inverses of the eighteen forms avoiding one form

For the four-density forms `coef` (variables `L, L', h, v_0..v_3`), `Rfd j0`
satisfies `Rfd j0 * coef = 2 I` and does not use the form `j0`:
`2L` from `L-1` (or `(2L-2v_0) + 2v_0`), `2L'` from `L'-1` (or
`(2h+2v_0) + (2L'-2h-2v_0)`), `2h = (2h+2v_i) - 2v_i` with block `i = 0`
(or `1`), and `2v_i` from `2v_i - 1` (or `2L - (2L-2v_i)`).
-/

namespace Young.FD
open Young.FM

def Rfd (j0 : Fin 18) (k : Fin 7) (j : Fin 18) : ℤ :=
  if k.val = 0 then
    (if j0.val = 0 then (if j.val = 2 ∨ j.val = 3 then 1 else 0) else (if j.val = 0 then 2 else 0))
  else if k.val = 1 then
    (if j0.val = 1 then (if j.val = 4 ∨ j.val = 5 then 1 else 0) else (if j.val = 1 then 2 else 0))
  else if k.val = 2 then
    (if j0.val = 2 ∨ j0.val = 4 then
      (if j.val = 8 then 1 else if j.val = 6 then -1 else 0)
    else (if j.val = 4 then 1 else if j.val = 2 then -1 else 0))
  else
    let i := k.val - 3
    (if j0.val = 2 + 4 * i then
      (if j.val = 0 then 2 else if j.val = 3 + 4 * i then -1 else 0)
    else (if j.val = 2 + 4 * i then 1 else 0))

theorem Rfd_inv : ∀ j0 : Fin 18, ∀ k l : Fin 7,
    ∑ j, Rfd j0 k j * coef j l = if k = l then 2 else 0 := by decide

theorem Rfd_zero : ∀ j0 : Fin 18, ∀ k : Fin 7, Rfd j0 k j0 = 0 := by decide

theorem Rfd_abs : ∀ j0 : Fin 18, ∀ k : Fin 7, ∑ j, |Rfd j0 k j| ≤ 3 := by decide

theorem coef_abs : ∀ j : Fin 18, ∑ l, |coef j l| ≤ 6 := by decide

end Young.FD
