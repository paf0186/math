import Teravainen.Cubes

/-! Interval cube counts for T (7.30) and the normalization on p. 52. -/

open Finset Review.Lemma1
noncomputable section
namespace Teravainen

theorem cubes_lower (k : Nat) (x : Int) (N : Nat) :
    ((N : Real) / (k + 1)) ^ (k + 1) <= ((cubes k (Ioc x (x + (N : Int)))).card : Real) := by
  by_cases hz : N = 0
  next => simp [hz]
  let m := (N - 1) / (k + 1)
  have a : (k + 1) * m <= N - 1 := Nat.mul_div_le _ _
  have b : N <= (m + 1) * (k + 1) := by
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
    have r := Nat.div_add_mod (N - 1) (k + 1)
    have s := Nat.mod_lt (N - 1) (by omega : 0 < k + 1)
    change (k + 1) * m + (N - 1) % (k + 1) = N - 1 at r
    omega
  let box := SProd.sprod (Icc (x + 1) (x + 1 + m))
    (Fintype.piFinset fun _ : Fin k => Icc (0 : Int) (m : Int))
  have sub : box <= cubes k (Ioc x (x + (N : Int))) := by
    intro p hp
    have h1 := mem_Icc.mp (mem_product.mp hp).1
    have h2 := Fintype.mem_piFinset.mp (mem_product.mp hp).2
    refine mem_cubes.mpr fun v => mem_Ioc.mpr ?_
    let s := univ.sum fun i => if v i then p.2 i else 0
    have lo : 0 <= s := sum_nonneg fun i _ => by
      have := mem_Icc.mp (h2 i)
      split <;> omega
    have hi : s <= (k : Int) * m := by
      calc
        s <= univ.sum (fun _ : Fin k => (m : Int)) := sum_le_sum fun i _ => by
          have := mem_Icc.mp (h2 i)
          split <;> omega
        _ = _ := by simp
    have aa : (k + 1 : Int) * m + 1 <= N := by
      exact_mod_cast (show (k + 1) * m + 1 <= N by omega)
    change x < p.1 + s /\ p.1 + s <= x + N
    rw [add_mul, one_mul] at aa
    omega
  have card : box.card = (m+1) ^ (k+1) := by
    simp only [box, card_product, Fintype.card_piFinset, prod_const, card_univ,
      Fintype.card_fin, Int.card_Icc]
    rw [pow_succ, mul_comm]
    rw [show x + 1 + (m : Int) + 1 - (x + 1) = ((m+1 : Nat) : Int) by push_cast; ring,
      sub_zero, show (m : Int) + 1 = ((m+1 : Nat) : Int) by push_cast; rfl, Int.toNat_natCast]
  calc
    _ <= ((m : Real) + 1) ^ (k+1) := by
      gcongr
      field_simp
      exact_mod_cast (b.trans_eq (Nat.mul_comm _ _))
    _ = (box.card : Real) := by rw [card]; push_cast; rfl
    _ <= _ := by exact_mod_cast card_le_card sub

theorem seg_eq {X H : Real} (hH : 0 <= H) :
    seg X H = Ioc (Int.floor X) (Int.floor X + ((seg X H).card : Int)) := by
  have h := Int.floor_mono (show X <= X + H by linarith)
  unfold seg
  rw [Int.card_Ioc, Int.toNat_of_nonneg (by omega)]
  congr 1
  omega

theorem seg_size {X H : Real} (hH : 0 <= H) :
    H - 1 <= ((seg X H).card : Real) /\ ((seg X H).card : Real) <= H + 1 := by
  have h := Int.floor_mono (show X <= X + H by linarith)
  have eq : ((seg X H).card : Int) = Int.floor (X + H) - Int.floor X := by
    rw [seg, Int.card_Ioc, Int.toNat_of_nonneg (by omega)]
  have e : ((seg X H).card : Real) = (Int.floor (X + H) : Real) - Int.floor X := by
    exact_mod_cast eq
  constructor <;> linarith [Int.floor_le X, Int.lt_floor_add_one X,
    Int.floor_le (X+H), Int.lt_floor_add_one (X+H)]

theorem seg_pos {X H : Real} (hH : 2 <= H) : (seg X H).Nonempty := by
  have a := (seg_size (X := X) (by linarith : 0 <= H)).1
  exact card_pos.mp (by exact_mod_cast (show 0 < ((seg X H).card : Real) by linarith))

theorem seg_lower (k : Nat) (X H : Real) (hH : 2 <= H) :
    (H / (2 * (k + 1 : Real))) ^ (k + 1) <= ((cubes k (seg X H)).card : Real) := by
  have h : 0 <= H := by linarith
  have a := (seg_size (X := X) h).1
  have b := cubes_lower k (Int.floor X) (seg X H).card
  rw [<- seg_eq h] at b
  refine le_trans ?_ b
  rw [show H / (2 * (k + 1 : Real)) = H / 2 / (k + 1 : Real) by field_simp]
  gcongr
  linarith

end Teravainen
