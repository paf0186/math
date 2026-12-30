import Teravainen.Labels

/-! The short range T (7.29), with slack for integer endpoints. -/

open Real
noncomputable section
namespace Teravainen

variable {X H L Y e d : Real}

structure ShortBlock (d Y L : Real) : Prop where
  lower : 2 * Y ^ (5 / 8 + d) <= L
  upper : 2 * L <= Y ^ (1 - d)

theorem ShortBlock.facts (hb : ShortBlock d Y L) (hy : 1 <= Y) (hd : 0 < d) :
    2 <= L /\ Y ^ (5 / 8 + d) <= L /\ L <= Y ^ (1 - d) /\
    Y ^ (1 / 2 + d) <= ((seg Y L).card : Real) /\
    ((seg Y L).card : Real) <= Y ^ (1 - d) /\
    (Int.floor Y : Real) + (seg Y L).card <= 3 * Y := by
  have ha := Real.one_le_rpow hy (show 0 <= 5/8 + d by linarith)
  have hl := hb.lower
  have hu := hb.upper
  have h1 := Real.rpow_le_rpow_of_exponent_le hy
    (show 1/2 + d <= 5/8 + d by linarith)
  have h2 := Real.rpow_le_self_of_one_le hy (show 1 - d <= 1 by linarith)
  have sz := seg_size (X := Y) (by linarith : 0 <= L)
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  all_goals linarith [Int.floor_le Y]

private theorem blocks_of_scale {T : Real} (ht : 0 < T) (hh : T <= H) :
    exists B : Nat, exists L : Real, H = B * L /\ T <= L /\ L <= 2 * T := by
  let B := Nat.floor (H/T)
  have h1 : 1 <= H/T := by field_simp; linarith
  have hB : 1 <= B := Nat.le_floor (by simpa using h1)
  have hb : 1 <= (B : Real) := by exact_mod_cast hB
  have bp : 0 < (B : Real) := by linarith
  have hlo : (B : Real) <= H/T := Nat.floor_le (by linarith)
  have hhi : H/T < (B : Real) + 1 := Nat.lt_floor_add_one _
  refine Exists.intro B (Exists.intro (H/B) (And.intro ?_ (And.intro ?_ ?_)))
  next => field_simp
  next => field_simp at hlo; field_simp; linarith
  next => field_simp at hhi; field_simp; nlinarith

theorem choose_blocks (hd : 0 < d) (hd' : d <= 1 / 32) (hde : 2 * d <= e)
    (hX : 1 <= X) (hlarge : 4 <= X ^ d)
    (hmin : X ^ (5 / 8 + e) <= H) (hmax : H <= X) :
    exists B : Nat, exists L : Real, H = B * L /\ 2 <= L /\
      forall a : Fin B, X <= start X L a /\ ShortBlock d (start X L a) L := by
  let t := 5/8 + 2*d
  let T := X ^ t
  have x0 : 0 < X := by linarith
  have t0 : 0 < T := Real.rpow_pos_of_pos x0 _
  have th : T <= H := (Real.rpow_le_rpow_of_exponent_le hX
    (show t <= 5/8 + e by unfold t; linarith)).trans hmin
  cases blocks_of_scale t0 th with | intro B h =>
  cases h with | intro L hb =>
  have eq := hb.1
  have lo := hb.2.1
  have hi := hb.2.2
  have L2 : 2 <= L := by
    have := Real.rpow_le_rpow_of_exponent_le hX (show d <= t by unfold t; linarith)
    change X ^ d <= T at this
    linarith
  refine Exists.intro B (Exists.intro L (And.intro eq (And.intro L2 ?_)))
  intro a
  let Y := start X L a
  have xy : X <= Y := by unfold Y start; exact le_add_of_nonneg_right (by positivity)
  have yx : Y <= 2*X := by
    have ab : (a.val : Real) <= B := by exact_mod_cast a.isLt.le
    unfold Y start
    nlinarith
  refine And.intro xy (ShortBlock.mk ?_ ?_)
  next =>
    calc
      2 * Y ^ (5/8 + d) <= 2 * (2 * X) ^ (5/8 + d) := by
        have y0 : 0 <= Y := by linarith
        gcongr
      _ <= 2 * (2 * X ^ (5/8 + d)) := by
        rw [Real.mul_rpow (by norm_num) x0.le]
        have ha := Real.rpow_le_self_of_one_le (by norm_num : (1 : Real) <= 2)
          (show 5/8 + d <= 1 by linarith)
        gcongr
      _ <= X ^ d * X ^ (5/8 + d) := by rw [<- mul_assoc]; norm_num; gcongr
      _ = T := by rw [<- Real.rpow_add x0]; unfold T t; ring_nf
      _ <= L := lo
  next =>
    calc
      2 * L <= 4 * T := by linarith
      _ <= X ^ d * X ^ t := mul_le_mul_of_nonneg_right hlarge t0.le
      _ <= X ^ (1 - d) := by
        rw [<- Real.rpow_add x0]
        apply Real.rpow_le_rpow_of_exponent_le hX
        unfold t
        linarith
      _ <= Y ^ (1 - d) := Real.rpow_le_rpow x0.le xy (by linarith)

end Teravainen
