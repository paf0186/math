import Eight.InitSecond

/- Young 2612.10047, Sections 4.4 and 4.5. Take one copy of the
first matrix for each channel of the second. -/
namespace Young.Eight.Rows
open Start OddPart
set_option synthInstance.maxSize 512

theorem initial : Initial := by
  intro x k n e u Q w _ _ h f z hw _ A B conf
  let L := D k*e
  let q := Q-1
  let l := L/2
  let j := l-u
  let J := 2*j
  let v := L-u
  let C := Sum z.Grid z.Grid
  let d := z.a*z.b*z.c*z.d
  have nc : Fintype.card C = 2*d := by
    simp [C, Squares.Grid, d]
    ring
  have pos := h.prime.two_le
  have hn : 0 < n := by omega
  have room : 100*(u+1) <= L := h.room
  have half : 2*l = L := h.half
  have qc : q+1 = Q := by have := h.positive; unfold q; omega
  have whole : q*L+L = n+u := by rw [<- Nat.succ_mul, Nat.succ_eq_add_one, qc]; exact h.order
  have total : q*L+v = n := by unfold v; omega
  have order : q*l+j = w := by
    have scale : 2*(q*l) = q*L := by rw [<- half]; ring
    unfold j
    omega
  let r : Layout L J v := Layout.mk (by unfold J j v; omega) (by unfold J j; omega)
  have even : Even (Fintype.card C) := by rw [nc]; exact even_two_mul _
  cases firstPart r hn f (h.firstWeight f) qc half (by omega) h.oddU even with
  | intro first =>
    let sh := shifts z.offset z.offset_lt (show j <= l by unfold j; omega)
      half (rfl : 2*j = J) order
    have small := secondPart sh r hn (Nat.succ_pos u) conf z.channels
      z.offset_X z.offset_Y z.offset_XT z.offset_YT (h.second z conf)
    cases small with | intro second =>
    exact Exists.intro d (And.intro z.odd (And.intro z.size
      (Start.assemble r total nc first second)))

end Young.Eight.Rows
