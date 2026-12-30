import Signed.Interface

/- Young 2612.10047, Theorem 2.1. Pairing the correction preserves
the odd multiplier in the starting width. -/
namespace Young.Eight.Rows.Signed

theorem assemble (start : StartGoal) (correct : CorrectGoal) (pair : PairGoal)
    (add : AddGoal) (matchRows : MatchGoal) : SignedWidthGoal := by
  cases correct with | intro C correct =>
  refine Exists.intro (1+2*C) ?_
  intro x k n e u Q hk pk h log sq
  let L := D k*e
  have room : 100*(u+1) <= L := h.room
  have hL : 1 <= L := by omega
  have split : (Q-1)*L + (L-u) = n := by
    have hp := h.positive
    have ho : Q*L = n+u := h.order
    have heq : (Q-1)*L + L = Q*L := by rw [<- Nat.succ_mul]; congr 1; omega
    omega
  have oddn : Odd n := by
    have ho : 2*(Q*(L/2)) = n+u := by
      calc
        _ = Q*(2*(L/2)) := by ring
        _ = _ := by rw [show 2*(L/2) = L from h.half, h.order]
    have ou := h.oddU
    rw [Nat.odd_iff] at ou
    rw [Nat.odd_iff]
    omega
  cases start pair add hk pk h log sq with | intro d hd =>
  cases hd.2.2 with | intro a =>
  cases correct hk pk h hd.1 hd.2.1 a with | intro m hm =>
  cases hm.2 with | intro F hF =>
  refine Exists.intro (d+2*m) (And.intro (hd.1.add_even (even_two_mul _))
    (And.intro ?_ (Exists.intro a.labels.tau (And.intro a.labels.free ?_))))
  . have hd' : d <= (B k)^2*L^14 := hd.2.1.trans (calc
      L^4 <= L^14 := Nat.pow_le_pow_right hL (by decide)
      _ <= (B k)^2*L^14 := by
        exact Nat.le_mul_of_pos_left _ (by unfold B; positivity))
    calc
      _ <= (B k)^2*L^14 + 2*(C*(B k)^2*L^14) :=
        Nat.add_le_add hd' (Nat.mul_le_mul_left _ hm.1)
      _ = _ := by ring
  have rows := add a.rows (pair a.labels.free hF.1)
  rw [hF.2, show 8*n*d + (8*n*m + 8*n*m) = 2*n*(4*(d+2*m)) by ring] at rows
  exact matchRows a.labels.free oddn (card_label split) rows

end Young.Eight.Rows.Signed
