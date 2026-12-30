import PrimeOrders.Primes.Nonempty

/- Restrict the prime input in Young 2612.10047v1, Lemma 9.1 to one
   residue class. Its squared norm then costs one logarithm times
   the actual theta sum for this class. -/
open Finset ZMod
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

open Removal

namespace Parseval

variable {m : Nat} [NeZero m] {s : Stage} {N n p : Nat}

def peak (d : ZMod m -> Complex) : Real :=
  univ.sup' univ_nonempty fun k => Norm.norm (dft d k)^2

theorem peak_nonneg (d : ZMod m -> Complex) : 0 <= peak d :=
  (sq_nonneg _).trans (le_sup' (fun k => Norm.norm (dft d k)^2) (mem_univ 0))

theorem energy_le_peak (a d : ZMod m -> Complex) :
    energy a d <= univ.sum (fun i => Norm.norm (a i)^2) * peak d := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos m) : (0 : Real) < m)
  unfold energy
  rw [<- mul_assoc, <- parseval, <- parseval, sum_mul]
  apply sum_le_sum
  intro k hk
  rw [transform_conv, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (le_sup' (fun j => Norm.norm (dft d j)^2) hk) (sq_nonneg _)

/-- A window depends only on the block number and the class of 2*n-1. -/
def key (s : Stage) (n : Nat) := (n/s.h, cls s.q n)

def input (s : Stage) (n : Nat) (i : ZMod m) : Complex :=
  let p := base s.h n + 1 + i.val
  if Membership.mem (window s n) p then (Real.log p : Complex) else 0

def offset (s : Stage) (n p : Nat) : ZMod m :=
  ((p - (base s.h n + 1) : Nat) : ZMod m)

/-- Sum over the primes in the class, omitting all zero coordinates. -/
theorem sum_input {A : Type} [AddCommMonoid A] (mm : m = 8*s.h) (n : Nat)
    (F : ZMod m -> Complex -> A) (zero : forall i, F i 0 = 0) :
    univ.sum (fun i => F i (input s n i)) =
      (window s n).sum (fun p => F (offset s n p) (Real.log p : Complex)) := by
  have decode (p : Nat) (hp : Membership.mem (window s n) p) :
      base s.h n + 1 + (offset s n p : ZMod m).val = p := by
    have bounds := mem_Ioc.mp (mem_filter.mp hp).1
    unfold offset
    rw [val_natCast_of_lt (by omega)]
    omega
  have inj : Set.InjOn (offset (m := m) s n) (window s n) := by
    intro p hp r hr eq
    exact (decode p hp).symm.trans (by rw [eq, decode r hr])
  symm
  apply sum_of_injOn _ inj (fun _ _ => mem_univ _)
  . intro i _ miss
    have no : Not (Membership.mem (window s n) (base s.h n + 1 + i.val)) := by
      intro hi
      apply miss
      exact Exists.intro _ (And.intro hi (by simp [offset]))
    simp only [input, ite_eq_right no, zero]
  . intro p hp
    simp only [input, decode p hp, ite_eq_left hp]

theorem input_energy (r : Sized N s) (large : 2 <= Real.log N) (mm : m = 8*s.h)
    (hn : Membership.mem (Icc N (2*N)) n) :
    univ.sum (fun i : ZMod m => Norm.norm (input s n i)^2) <=
      2 * Real.log N * blockTheta s n := by
  have hp := r.hp
  have size : 100*s.h <= N := by have := r.short; nlinarith
  have start := (geometry hp size hn hp).2.2
  have np : 0 < N := by omega
  have lg : Real.log (2*N : Nat) <= 2 * Real.log N := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)]
  rw [sum_input mm n (fun _ z => Norm.norm z^2) (by simp)]
  change _ <= 2 * Real.log N * (window s n).sum (fun p => Real.log p)
  rw [mul_sum]
  apply sum_le_sum
  intro p hw
  have mem := mem_filter.mp hw
  have one := mem.2.1.one_lt.le
  have upper : p <= 2*N := by
    have := mem_Ioc.mp mem.1
    have := (mem_Icc.mp hn).2
    have := Nat.div_add_mod n s.h
    omega
  have le := (Real.log_le_log (by exact_mod_cast mem.2.1.pos : (0 : Real) < p)
    (by exact_mod_cast upper : (p : Real) <= (2*N : Nat))).trans lg
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  exact mul_le_mul_of_nonneg_right le (Real.log_nonneg (by exact_mod_cast one))

omit [NeZero m] in
/-- At a failed output the mask is one on the class and no extra prime
    divides the difference. Only the subtracted mean remains. -/
theorem kernel_of_fail (hp : 0 < s.h) (mm : m = 8*s.h)
    (start : base s.h n + (4*s.h+1) = s.h*(n/s.h)) (fail : Not (pass s n))
    (hw : Membership.mem (window s n) p) :
    kernel s.q s.h (extras s) (n/s.h) ((pos s.h (n%s.h) : ZMod m) - offset s n p) =
      ((-rho s : Real) : Complex) := by
  have mem := mem_filter.mp hw
  have bounds := mem_Ioc.mp mem.1
  have rem := Nat.mod_lt n hp
  have div := Nat.div_add_mod n s.h
  have w : s.h*(n/s.h) + ((pos s.h (n%s.h) : ZMod m) - offset s n p).val =
      2*n-1-p := by
    unfold offset pos
    rw [<- Nat.cast_sub (by omega), val_natCast_of_lt (by omega)]
    omega
  have dvd : Dvd.dvd s.q (2*n-1-p) :=
    (Nat.modEq_iff_dvd' (by omega : p <= 2*n-1)).mp
      (mem.2.2.trans (Nat.mod_modEq _ _))
  unfold kernel mask
  rw [w, ite_eq_left dvd]
  unfold rho
  rw [<- sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro e he
  have no : Not (Dvd.dvd e (2*n-1-p)) := fun d =>
    fail (Exists.intro p (And.intro hw (Exists.intro e (And.intro he d))))
  rw [spike, ite_eq_right no, zero_sub]

theorem conv_of_fail (hp : 0 < s.h) (mm : m = 8*s.h)
    (start : base s.h n + (4*s.h+1) = s.h*(n/s.h)) (fail : Not (pass s n)) :
    conv (input s n) (kernel s.q s.h (extras s) (n/s.h)) (pos s.h (n%s.h) : ZMod m) =
      ((blockTheta s n * -rho s : Real) : Complex) := by
  unfold conv
  rw [sum_input mm n (fun i z =>
    z * kernel s.q s.h (extras s) (n/s.h) ((pos s.h (n%s.h) : ZMod m) - i))
    (fun _ => zero_mul _)]
  change _ = (((window s n).sum (fun p => Real.log p) * -rho s : Real) : Complex)
  rw [sum_mul, Complex.ofReal_sum]
  apply sum_congr rfl
  intro p hw
  rw [kernel_of_fail hp mm start fail hw, Complex.ofReal_mul]

omit [NeZero m] in
/-- Distinct integers in one block give distinct output coordinates. -/
theorem output_inj (hp : 0 < s.h) (mm : m = 8*s.h) {i j : Nat}
    (same : i/s.h = j/s.h)
    (eq : (pos s.h (i%s.h) : ZMod m) = (pos s.h (j%s.h) : ZMod m)) :
    i = j := by
  have val (n : Nat) : (pos s.h (n%s.h) : ZMod m).val = pos s.h (n%s.h) := by
    have := Nat.mod_lt n hp
    exact val_natCast_of_lt (by unfold pos; omega)
  have h := congrArg ZMod.val eq
  rw [val, val] at h
  unfold pos at h
  have a := Nat.div_add_mod i s.h
  have b := Nat.div_add_mod j s.h
  rw [same] at a
  omega

/-- Use the input of a single representative n for all failures in its
    block and class. Count only their outputs in the convolution energy. -/
theorem failure_energy (r : Sized N s) (mm : m = 8*s.h) {S : Finset Nat}
    (same : forall j, Membership.mem S j -> key s j = key s n)
    (bad : forall j, Membership.mem S j -> Membership.mem (Icc N (2*N)) j /\
      Not (pass s j)) :
    (S.card : Real) * (blockTheta s n * -rho s)^2 <=
      energy (m := m) (input s n) (kernel s.q s.h (extras s) (n/s.h)) := by
  let out := fun j : Nat => (pos s.h (j%s.h) : ZMod m)
  have hp := r.hp
  have size : 100*s.h <= N := by have := r.short; nlinarith
  have inj : Set.InjOn out S := by
    intro i hi j hj eq
    exact output_inj hp mm (congrArg Prod.fst ((same i hi).trans (same j hj).symm)) eq
  unfold energy
  rw [<- nsmul_eq_mul, <- sum_const]
  apply sum_le_sum_of_injOn out inj
  . exact fun _ _ => mem_univ _
  . intro j hj
    have ht : j/s.h = n/s.h := congrArg Prod.fst (same j hj)
    have ha : cls s.q j = cls s.q n := congrArg Prod.snd (same j hj)
    have coeffs : (input s j : ZMod m -> Complex) = input s n := by
      funext i
      simp only [input, window, base, ht, ha]
      congr 1
    have weights : blockTheta s j = blockTheta s n := by
      simp only [blockTheta, base, ht, ha]
    have start := (geometry hp size (bad j hj).1 hp).2.2
    have e := conv_of_fail hp mm start (bad j hj).2
    rw [coeffs, ht, weights] at e
    unfold out
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  . exact fun _ _ _ => sq_nonneg _

theorem cancel_weight {A L D W R H h : Real} (a0 : 0 <= A)
    (rp : 0 < R) (Hp : 0 < H) (hp : 0 < h) (thick : H/(8*h) <= W)
    (bound : A * (W * -R)^2 <= 2*L*W*D) :
    A <= 16*L*h / (R^2*H) * D := by
  have wp : 0 < W := lt_of_lt_of_le (by positivity) thick
  apply le_of_mul_le_mul_right _ (show 0 < H/(8*h) * W * R^2 by positivity)
  calc
    _ <= A * (W * W * R^2) := by gcongr
    _ = A * (W * -R)^2 := by ring
    _ <= 2*L*W*D := bound
    _ = _ := by field_simp; ring

theorem class_bound (r : Sized N s) (large : 2 <= Real.log N) (rp : 0 < rho s)
    {h : Real} (hp : 0 < h) (mm : m = 8*s.h) (z : Prod Nat Nat) :
    (((thickErrors N s h).filter (fun j => key s j = z)).card : Real) <=
      16*Real.log N*h / ((rho s)^2*s.h) *
        peak (m := m) (kernel s.q s.h (extras s) z.1) := by
  let S := (thickErrors N s h).filter fun j => key s j = z
  have dp := peak_nonneg (m := m) (kernel s.q s.h (extras s) z.1)
  rcases S.eq_empty_or_nonempty with emp | ne
  . have lp : 0 < Real.log N := by linarith
    change (S.card : Real) <= _
    rw [emp, card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) dp
  refine ne.elim fun n hn => ?_
  have rep := mem_filter.mp hn
  have good := mem_filter.mp rep.1
  have same (j : Nat) (hj : Membership.mem S j) : key s j = key s n :=
    (mem_filter.mp hj).2.trans rep.2.symm
  have bad (j : Nat) (hj : Membership.mem S j) :
      Membership.mem (Icc N (2*N)) j /\ Not (pass s j) := by
    have hbad := mem_filter.mp (mem_filter.mp hj).1
    exact And.intro hbad.1 hbad.2.1
  apply cancel_weight (Nat.cast_nonneg _) rp (Nat.cast_pos.mpr r.hp) hp good.2.2
  apply (failure_energy r mm same bad).trans
  apply (energy_le_peak _ _).trans
  have ht : n/s.h = z.1 := congrArg Prod.fst rep.2
  rw [ht]
  exact mul_le_mul_of_nonneg_right (input_energy r large mm good.1) dp

end Parseval

open Parseval

/-- Sum the bound for each block over all s.q classes. -/
theorem restricted_energy : RestrictedEnergy := by
  refine Exists.intro 16 (And.intro (by norm_num) ?_)
  intro N s r large _ rp h h1 m inst mm
  have hp : 0 < h := by linarith
  have qp : 0 < s.q := r.dy.elim fun i eq => by rw [eq]; positivity
  let T := SProd.sprod (range (blocks N s.h)) (range s.q)
  have maps : Set.MapsTo (key s) (thickErrors N s h) T := by
    intro n hn
    have hi := (mem_Icc.mp (mem_filter.mp hn).1).2
    exact mem_product.mpr (And.intro
      (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi)))
      (mem_range.mpr (Nat.mod_lt _ qp)))
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  let C := 16*Real.log N*h / ((rho s)^2*s.h)
  let D := fun t => peak (m := m) (kernel s.q s.h (extras s) t)
  calc
    _ <= T.sum (fun z => C * D z.1) :=
      sum_le_sum fun z _ => class_bound r large rp hp mm z
    _ = (s.q : Real) * (C * peakSum N s m) := by
      unfold T
      rw [sum_product]
      simp only [sum_const, card_range, nsmul_eq_mul, <- mul_sum]
      rfl
    _ = _ := by unfold C; ring

end Young.PrimeOrders.Primes
