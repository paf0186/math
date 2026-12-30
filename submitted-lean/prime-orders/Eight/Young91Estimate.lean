import Eight.Young91Rho
import Eight.Young91Window

/- Young 2612.10047, Lemma 9.1. Sum the fourth moment over the
   frequencies and apply Cauchy-Schwarz over the blocks. -/
open Finset ZMod
noncomputable section
namespace Young.PrimeOrders.Removal

variable {m : Nat} [NeZero m]

theorem total_energy {B : Nat} {A K : Real}
    (a d : Nat -> ZMod m -> Complex)
    (small : forall t, Membership.mem (range B) t ->
      univ.sum (fun i => Norm.norm (a t i)^2) <= A)
    (fourth : forall k, (range B).sum (fun t => Norm.norm (dft (d t) k)^4) <= K) :
    ((range B).sum (fun t => energy (a t) (d t)))^2 <=
      B * (A^2 * ((m : Real)*K)) := by
  have cs := sum_mul_sq_le_sq_mul_sq (range B) (fun _ => (1 : Real))
    (fun t => energy (a t) (d t))
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at cs
  apply cs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ <= (range B).sum (fun t => A^2 *
        univ.sum (fun k => Norm.norm (dft (d t) k)^4)) := by
      apply sum_le_sum
      intro t ht
      apply (conv_energy (a t) (d t)).trans
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
      rw [sq, sq]
      exact mul_self_le_mul_self (sum_nonneg fun _ _ => sq_nonneg _) (small t ht)
    _ <= _ := by
      rw [<- mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [card_univ, ZMod.card, nsmul_eq_mul] using
        sum_le_card_nsmul univ _ _ (fun k _ => fourth k)

variable {s : Stage} {N : Nat}

theorem block_bounds (hp : 0 < s.h) (size : s.h <= N) :
    N <= (blocks N s.h : Real)*s.h /\ (blocks N s.h : Real)*s.h <= 3*N := by
  have top := Nat.div_mul_le_self (2*N) s.h
  have low : 2*N < 2*N/s.h*s.h+s.h := Nat.lt_div_mul_add hp
  have lo : N <= blocks N s.h * s.h := by unfold blocks; rw [Nat.succ_mul]; omega
  have hi : blocks N s.h * s.h <= 3*N := by unfold blocks; rw [Nat.succ_mul]; omega
  exact_mod_cast And.intro lo hi

private theorem remainder_cost {y q B h M : Real} (y1 : 1 <= y) (q0 : 0 <= q)
    (qy : q <= y) (B0 : 0 <= B) (hp : 0 < h) (hy : h <= y)
    (room : y^10 <= B*h) (M0 : 0 <= M) (My : M <= 2*y) :
    4*(16*q*(2*y)^4*M^4 + 48*B*M^2) <= 20000*B*y^2 := by
  have yp : 0 < y := by linarith
  have y9 : y^9 <= B := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ <= y^9*y := by gcongr
      _ = y^10 := by ring
      _ <= _ := room
  have small : q*y^8 <= B*y^2 := by
    calc
      _ <= y*y^8 := by gcongr
      _ = y^9 := by ring
      _ <= B := y9
      _ <= B*y^2 := le_mul_of_one_le_right B0 (by nlinarith)
  calc
    _ <= 4*(16*q*(2*y)^4*(2*y)^4 + 48*B*(2*y)^2) := by gcongr
    _ <= _ := by linarith only [small, show 0 <= B*y^2 by positivity]

theorem fourth_on_blocks (r : Sized N s) (large : 2 <= Real.log N)
    (long : Real.log N <= s.h) (mm : m = 8*s.h) (k : ZMod m) :
    (range (blocks N s.h)).sum (fun t =>
      Norm.norm (dft (kernel s.q s.h (extras s) t) k)^4) <=
        20000*blocks N s.h*s.Y^2 := by
  have qp : 0 < s.q := r.dy.elim fun i eq => by rw [eq]; positivity
  have hp := r.hp
  have hy := r.lower
  have y1 : 1 <= s.Y := by linarith
  have yp : 0 < s.Y := by linarith
  have b (e : Nat) (he : Membership.mem (extras s) e) := extra_bounds yp he
  have pr (e : Nat) (he : Membership.mem (extras s) e) := (b e he).2.2
  have upper (e : Nat) (he : Membership.mem (extras s) e) := (b e he).2.1
  have em (e : Nat) (he : Membership.mem (extras s) e) : m < e := by
    rw [mm]
    have le : (8 : Real)*s.h < e := by linarith only [hy, (b e he).1, y1]
    exact_mod_cast le
  have qy : (s.q : Real) <= s.Y := by linarith [r.small]
  have cop (e : Nat) (he : Membership.mem (extras s) e) : e.Coprime s.q := by
    have lt : s.q < e := Nat.cast_lt.mp (qy.trans_lt (b e he).1)
    exact (pr e he).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt qp lt)
  have sz : s.h <= N := by have := r.short; nlinarith
  have bb := block_bounds hp sz
  apply (kernel_moment qp hp (by omega : s.h <= m) pr em cop upper _ k).trans
  exact remainder_cost y1 (Nat.cast_nonneg _) qy (Nat.cast_nonneg _) (Nat.cast_pos.mpr hp)
    (by linarith) (r.scale.trans bb.1) (Nat.cast_nonneg _) (extras_card yp)

theorem raw_bound (r : Sized N s) (large : 2 <= Real.log N) (long : Real.log N <= s.h) :
    ((Icc N (2*N)).sum (fun n => (raw s n)^2))^2 <=
      1474560000 * (N : Real)^2 * s.h^3 * Real.log N^14 := by
  have hp := r.hp
  have size : 100*s.h <= N := by have := r.short; nlinarith
  have sz : s.h <= N := by omega
  have yp : 0 < s.Y := by linarith [r.lower]
  have lp : 0 < Real.log N := by linarith
  let m := 8*s.h
  let _ : NeZero m := NeZero.of_pos (by unfold m; positivity)
  let B := blocks N s.h
  have t := total_energy (B := B) (m := m) (coeff s.h) (kernel s.q s.h (extras s))
    (fun _ ht => coeff_energy hp rfl large sz ht) (fourth_on_blocks r large long rfl)
  have subset := raw_le (N := N) (s := s) (m := m) hp rfl size
  have first := mul_self_le_mul_self (sum_nonneg fun _ _ => sq_nonneg _) subset
  rw [<- sq, <- sq] at first
  apply first.trans (t.trans ?_)
  have bh : (B : Real) * s.h <= 3*N := (block_bounds hp sz).2
  calc
    _ = 163840000 * ((B : Real)*s.h)^2 * s.h * Real.log N^4 * s.Y^2 := by
      unfold m B
      push_cast
      ring
    _ <= 163840000 * (3*(N : Real))^2 * s.h * Real.log N^4 *
        (s.h*Real.log N^5)^2 := by gcongr; exact r.upper
    _ = _ := by ring

end Young.PrimeOrders.Removal
