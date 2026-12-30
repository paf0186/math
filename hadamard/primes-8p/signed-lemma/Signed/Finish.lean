import Signed.Interface

/-! The cofactor conclusion at the original width of Young
2612.10047, Theorem 2.1. The width constant is independent of the
cofactor, packet cutoff and auxiliary order. -/
namespace Young.Eight.Rows.Signed

theorem cells_of_signedWidth (widths : SignedWidthGoal) (filler : FillGoal) :
    Exists fun C : Nat => forall {x k n e u Q r : Nat},
      2 <= k -> Packets x k -> Dimensions x k 10 n e u Q ->
      10 <= Real.log u -> ThreeSquares (u+1) ->
      C*(B k)^3*(D k*e)^14 <= r -> H (4*r) -> Cells (4*n*r) := by
  cases widths with
  | intro C widths =>
    refine Exists.intro C ?_
    intro x k n e u Q r hk packets dims logU gap room seed
    have even : Even (Q*(D k*e)) :=
      (((even_two_mul (g k)).mul_right (G k)).mul_right e).mul_left Q
    rw [dims.order, Nat.even_iff] at even
    have oddU := Nat.odd_iff.mp dims.oddU
    have oddN : Odd n := Nat.odd_iff.mpr (by omega)
    have labels : Fintype.card (Label (Q-1) (D k*e) (D k*e-u)) = 2*n := by
      apply card_label
      have eq : (Q-1)*(D k*e) + D k*e = n+u := by
        rw [<- Nat.add_one_mul, Nat.sub_add_cancel dims.positive, dims.order]
      have enough := dims.room
      omega
    cases widths hk packets dims logU gap with
    | intro d h =>
      cases h.2.2 with
      | intro tau ht =>
        have fit : d * B k <= r :=
          (Nat.mul_le_mul_right _ h.2.1).trans (by
            convert room using 1
            ring)
        exact filler ht.1 oddN labels hk h.1 fit ht.2
          (packets.width oddN.pos (by have := dims.limit; omega)) seed

end Young.Eight.Rows.Signed
