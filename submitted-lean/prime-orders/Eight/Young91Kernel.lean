import Eight.Young91Moment
import Eight.Young91Fourier

/- Young 2612.10047, Lemma 9.1. A prime contributes at most one
   hit on the cycle. On a progression of blocks it hits once per period. -/
open Finset ZMod
noncomputable section
namespace Young.PrimeOrders.Removal

variable {m : Nat} [NeZero m]

def spike (e n : Nat) : Real := (if Dvd.dvd e n then 1 else 0) - 1 / (e : Real)

def mask (q n : Nat) (w : Real) : Real := if Dvd.dvd q n then w else 0

def wave (q h : Nat) (v : ZMod m -> Real) (e t : Nat) : Real :=
  univ.sum (fun j => mask q (h*t+j.val) (v j) * spike e (h*t+j.val))

def kernel (q h : Nat) (E : Finset Nat) (t : Nat) (j : ZMod m) : Complex :=
  (mask q (h*t+j.val) (E.sum fun e => spike e (h*t+j.val)) : Real)

private theorem spike_mean {e l : Nat} (ep : 0 < e) (co : e.Coprime l) (z : Nat) :
    (range e).sum (fun k => spike e (z+l*k)) = 0 := by
  let r := fun k => (z+l*k)%e
  have maps : Set.MapsTo r (range e) (range e) :=
    fun k _ => mem_range.mpr (Nat.mod_lt _ ep)
  have inj : Set.InjOn r (range e) := by
    intro i hi j hj eq
    have mod : Nat.ModEq e (z+l*i) (z+l*j) := eq
    exact (Nat.ModEq.cancel_left_of_coprime co
      (mod.add_left_cancel' z)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have pick := surjOn_of_injOn_of_card_le r maps inj le_rfl (mem_range.mpr ep)
  refine pick.elim fun k hk => ?_
  have unique (i : Nat) (hi : Membership.mem (range e) i) :
      Dvd.dvd e (z+l*i) <-> i = k := by
    rw [Nat.dvd_iff_mod_eq_zero]
    change r i = 0 <-> i = k
    rw [<- hk.2]
    exact Iff.intro (fun eq => inj hi hk.1 eq) (fun eq => congrArg r eq)
  have hits : (range e).sum (fun i => if Dvd.dvd e (z+l*i) then (1 : Real) else 0) = 1 := by
    rw [sum_eq_single_of_mem k hk.1]
    . rw [ite_eq_left ((unique k hk.1).mpr rfl)]
    . intro i hi ik
      rw [ite_eq_right (mt (unique i hi).mp ik)]
  unfold spike
  rw [sum_sub_distrib, hits, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

private theorem spike_bound {e : Nat} (me : m <= e) (z : Nat) (u : ZMod m -> Real)
    (small : forall j, abs (u j) <= 1) :
    abs (univ.sum fun j => u j * spike e (z+j.val)) <= 2 := by
  have ep := lt_of_lt_of_le (NeZero.pos m) me
  have hit : abs (univ.sum fun j => u j *
      (if Dvd.dvd e (z+j.val) then (1 : Real) else 0)) <= 1 := by
    by_cases ex : Exists fun j : ZMod m => Dvd.dvd e (z+j.val)
    . refine ex.elim fun j hj => ?_
      rw [sum_eq_single_of_mem j (mem_univ _)]
      . simpa [hj] using small j
      . intro i _ ne
        have miss : Not (Dvd.dvd e (z+i.val)) := by
          intro hi
          have md := (Nat.modEq_zero_iff_dvd.mpr hi).trans
            (Nat.modEq_zero_iff_dvd.mpr hj).symm
          exact ne (ZMod.val_injective m ((md.add_left_cancel' z).eq_of_lt_of_lt
            (i.val_lt.trans_le me) (j.val_lt.trans_le me)))
        simp [miss]
    . push Not at ex
      simp [ex]
  have avg : abs (univ.sum fun j => u j * (1 / (e : Real))) <= 1 := by
    rw [<- sum_mul, abs_mul, abs_of_pos (by positivity : (0 : Real) < 1/e)]
    have sums : abs (univ.sum u) <= m := by
      apply (abs_sum_le_sum_abs _ _).trans
      simpa [ZMod.card] using sum_le_card_nsmul univ (fun j => abs (u j)) 1 (fun j _ => small j)
    field_simp
    exact sums.trans (Nat.cast_le.mpr me)
  simp only [spike, mul_sub, sum_sub_distrib]
  exact (abs_sub _ _).trans (by linarith only [hit, avg])

private theorem shift_dvd (q h t d k j : Nat) (qd : Dvd.dvd q d) :
    Dvd.dvd q (h*(t+d*k)+j) <-> Dvd.dvd q (h*t+j) := by
  rw [show h*(t+d*k)+j = (h*t+j) + h*(d*k) by ring]
  exact Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left qd _) _)

theorem wave_centered {q h : Nat} {E : Finset Nat}
    (qp : 0 < q) (hp : 0 < h) (hm : h <= m)
    (pr : forall e, Membership.mem E e -> e.Prime)
    (large : forall e, Membership.mem E e -> m < e)
    (cop : forall e, Membership.mem E e -> e.Coprime q)
    (v : ZMod m -> Real) (small : forall j, abs (v j) <= 1) :
    Centered q E (wave q h v) := by
  refine { qp := qp, prime := pr, cop := cop, bound := ?_, shift := ?_, mean := ?_ }
  . intro e he t
    apply spike_bound (large e he).le
    intro j
    unfold mask
    split
    . exact small j
    . norm_num
  . intro e he d qd ed t k
    unfold wave
    apply sum_congr rfl
    intro j _
    simp only [mask, spike, shift_dvd _ _ _ _ _ _ qd, shift_dvd _ _ _ _ _ _ ed]
  . intro e he d qd co t
    have eh := (pr e he).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hp (lt_of_le_of_lt hm (large e he)))
    unfold wave
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    have same (k : Nat) : mask q (h*(t+d*k)+j.val) (v j) =
        mask q (h*t+j.val) (v j) := by simp only [mask, shift_dvd _ _ _ _ _ _ qd]
    simp only [same, <- mul_sum]
    simp only [show forall k, h*(t+d*k)+j.val =
      h*t+j.val+h*d*k from fun k => by ring, spike_mean (pr e he).pos (eh.mul_right co), mul_zero]

private theorem wave_sum (q h t : Nat) (E : Finset Nat) (v : ZMod m -> Real) :
    univ.sum (fun j => v j * mask q (h*t+j.val)
      (E.sum fun e => spike e (h*t+j.val))) = E.sum (fun e => wave q h v e t) := by
  unfold wave
  rw [sum_comm (s := E)]
  apply sum_congr rfl
  intro j _
  by_cases yes : Dvd.dvd q (h*t+j.val) <;> simp [mask, yes, mul_sum]

private theorem norm_fourth (z : Complex) :
    Norm.norm z ^ 4 <= 2*z.re^4 + 2*z.im^4 := by
  rw [show Norm.norm z ^ 4 = (Norm.norm z ^ 2)^2 by ring, Complex.sq_norm,
    Complex.normSq_apply]
  rw [<- sub_nonneg, show 2*z.re^4 + 2*z.im^4 - (z.re*z.re+z.im*z.im)^2 =
    (z.re^2-z.im^2)^2 by ring]
  exact sq_nonneg _

theorem kernel_moment {q h : Nat} {E : Finset Nat} {R : Real}
    (qp : 0 < q) (hp : 0 < h) (hm : h <= m)
    (pr : forall e, Membership.mem E e -> e.Prime)
    (large : forall e, Membership.mem E e -> m < e)
    (cop : forall e, Membership.mem E e -> e.Coprime q)
    (upper : forall e, Membership.mem E e -> (e : Real) <= R)
    (B : Nat) (k : ZMod m) :
    (range B).sum (fun t => Norm.norm (dft (kernel q h E t) k)^4) <=
      4 * (16*q*R^4 * E.card^4 + 48*B*(E.card : Real)^2) := by
  let w := fun j => stdAddChar (-(j*k))
  have re (j : ZMod m) : abs (w j).re <= 1 :=
    (Complex.abs_re_le_norm _).trans (AddChar.norm_apply _ _).le
  have im (j : ZMod m) : abs (w j).im <= 1 :=
    (Complex.abs_im_le_norm _).trans (AddChar.norm_apply _ _).le
  have re_eq (t : Nat) : (dft (kernel q h E t) k).re =
      E.sum (fun e => wave q h (fun j => (w j).re) e t) := by
    simp only [dft_apply, smul_eq_mul, kernel, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact wave_sum q h t E (fun j => (w j).re)
  have im_eq (t : Nat) : (dft (kernel q h E t) k).im =
      E.sum (fun e => wave q h (fun j => (w j).im) e t) := by
    simp only [dft_apply, smul_eq_mul, kernel, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact wave_sum q h t E (fun j => (w j).im)
  apply (sum_le_sum (fun t _ => norm_fourth (dft (kernel q h E t) k))).trans
  simp only [sum_add_distrib, <- mul_sum, re_eq, im_eq]
  have r := fourth_moment (wave_centered qp hp hm pr large cop _ re) upper B
  have i := fourth_moment (wave_centered qp hp hm pr large cop _ im) upper B
  linarith only [r, i]

end Young.PrimeOrders.Removal
