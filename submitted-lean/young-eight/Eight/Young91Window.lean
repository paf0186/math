import Eight.PrimeReplacement
import Eight.Young91Kernel

/- The window in Young 2612.10047, Section 8, and the convolution
   identity in Lemma 9.1. -/
open Finset ZMod
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Removal

variable {m : Nat} [NeZero m]

def coeff (h t : Nat) (i : ZMod m) : Complex :=
  let p := h*t-4*h+i.val
  if i.val < h /\ p.Prime then (Real.log p : Complex) else 0

def pos (h u : Nat) : Nat := 4*h+2*u-1

def raw (s : Stage) (n : Nat) : Real :=
  (window s n).sum (fun p => Real.log p *
    (extras s).sum fun e => spike e (2*n-1-p))

def scale (s : Stage) : Real := (s.q.totient : Real) / (s.h * rho s)

private theorem spike_sum (s : Stage) (w : Nat) :
    (extras s).sum (fun e => spike e w) =
      (((extras s).filter fun e => Dvd.dvd e w).card : Real) - rho s := by
  unfold spike rho
  rw [sum_sub_distrib, <- sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem error_eq {s : Stage} (hp : 0 < s.h) (rp : 0 < rho s) (n : Nat) :
    test s n - first s n = scale s * raw s n := by
  unfold raw test first
  change scale s * _ - (s.q.totient : Real) / s.h *
    (window s n).sum (fun p => Real.log p) = _
  simp only [spike_sum, mul_sub, sum_sub_distrib, <- sum_mul]
  unfold scale
  field_simp

private theorem cls_iff (n p q : Nat) (le : p <= 2*n-1) :
    Nat.ModEq q p (cls q n) <-> Dvd.dvd q (2*n-1-p) := by
  rw [<- Nat.modEq_iff_dvd' le]
  exact Iff.intro (fun h => h.trans (Nat.mod_modEq _ _))
    (fun h => h.trans (Nat.mod_modEq _ _).symm)

omit [NeZero m] in
private theorem position {n h : Nat} (hp : 0 < h) (mm : m = 8*h)
    (i : Nat) (ih : i < h) :
    ((pos h (n%h) : ZMod m) - (i : ZMod m)).val = pos h (n%h)-i := by
  have rem := Nat.mod_lt n hp
  unfold pos
  rw [<- Nat.cast_sub (by omega)]
  exact ZMod.val_natCast_of_lt (by omega)

theorem raw_eq {s : Stage} {n : Nat} (hp : 0 < s.h) (mm : m = 8*s.h)
    (start : base s.h n + (4*s.h+1) = s.h*(n/s.h)) :
    (raw s n : Complex) =
      conv (coeff s.h (n/s.h)) (kernel s.q s.h (extras s) (n/s.h))
        (pos s.h (n%s.h) : ZMod m) := by
  let b := base s.h n
  let I := Ioc b (b+s.h)
  let ix := fun p : Nat => ((p-(b+1) : Nat) : ZMod m)
  have val (p : Nat) (ph : Membership.mem I p) : (ix p).val = p-(b+1) := by
    have hi := mem_Ioc.mp ph
    exact val_natCast_of_lt (by omega)
  have inj : Set.InjOn ix I := by
    intro p hp' r hr eq
    have same := congrArg ZMod.val eq
    rw [val p hp', val r hr] at same
    have p1 := mem_Ioc.mp hp'
    have r1 := mem_Ioc.mp hr
    omega
  unfold raw window conv
  rw [sum_filter, Complex.ofReal_sum]
  apply sum_of_injOn ix inj (fun _ _ => mem_univ _)
  . intro i _ miss
    have big : Not (i.val < s.h) := by
      intro ih
      apply miss
      refine Exists.intro (b+1+i.val) (And.intro (mem_Ioc.mpr (by omega)) ?_)
      simp [ix]
    simp [coeff, big]
  intro p ph
  have hi := mem_Ioc.mp ph
  have v := val p ph
  have ih : p-(b+1) < s.h := by omega
  have j := position (n := n) hp mm _ ih
  change ((pos s.h (n%s.h) : ZMod m) - ix p).val = _ at j
  have rem := Nat.mod_lt n hp
  have div := Nat.div_add_mod n s.h
  change b + (4*s.h+1) = s.h*(n/s.h) at start
  have pv : s.h*(n/s.h)-4*s.h+(ix p).val = p := by omega
  have w : s.h*(n/s.h) + ((pos s.h (n%s.h) : ZMod m)-ix p).val = 2*n-1-p := by
    rw [j]
    unfold pos
    omega
  have iff := cls_iff n p s.q (by omega)
  have small : (ix p).val < s.h := by omega
  simp only [coeff, kernel, pv, w, iff, small, true_and, mask]
  by_cases pr : p.Prime <;> by_cases dv : Dvd.dvd s.q (2*n-1-p) <;> simp [pr, dv]

def blocks (N h : Nat) := 2*N/h + 1

def energy (a d : ZMod m -> Complex) : Real :=
  univ.sum fun j => Norm.norm (conv a d j)^2

theorem raw_le {s : Stage} {N : Nat} (hp : 0 < s.h) (mm : m = 8*s.h)
    (size : 100*s.h <= N) :
    (Icc N (2*N)).sum (fun n => (raw s n)^2) <=
      (range (blocks N s.h)).sum (fun t =>
        energy (m := m) (coeff s.h t) (kernel s.q s.h (extras s) t)) := by
  let idx := fun n : Nat => (n/s.h, (pos s.h (n%s.h) : ZMod m))
  let T := SProd.sprod (range (blocks N s.h)) (univ : Finset (ZMod m))
  let f := fun p : Prod Nat (ZMod m) => Norm.norm
    (conv (coeff s.h p.1) (kernel s.q s.h (extras s) p.1) p.2)^2
  have val (n : Nat) : (idx n).2.val = pos s.h (n%s.h) := by
    have rem := Nat.mod_lt n hp
    exact val_natCast_of_lt (by unfold pos; omega)
  have inj : Set.InjOn idx (Icc N (2*N) : Finset Nat) := by
    intro i _ j _ eq
    have same : i/s.h = j/s.h := congrArg Prod.fst eq
    have v := congrArg (fun p => p.2.val) eq
    change (idx i).2.val = (idx j).2.val at v
    rw [val, val] at v
    unfold pos at v
    have a := Nat.div_add_mod i s.h
    have b := Nat.div_add_mod j s.h
    rw [same] at a
    omega
  apply le_trans (b := T.sum f)
  . apply sum_le_sum_of_injOn idx inj
    . intro p pm
      refine (mem_image.mp pm).elim fun n nn => ?_
      rw [<- nn.2]
      exact mem_product.mpr (And.intro
        (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp nn.1).2)))
        (mem_univ _))
    . intro n hn
      have start := (geometry hp size hn hp).2.2
      have e := raw_eq hp mm start
      change (raw s n)^2 <= Norm.norm (conv (coeff s.h (n/s.h))
        (kernel s.q s.h (extras s) (n/s.h)) (pos s.h (n%s.h) : ZMod m))^2
      rw [<- e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    . exact fun _ _ _ => sq_nonneg _
  . unfold T
    rw [sum_product]
    exact le_rfl

theorem coeff_energy {N h t : Nat} (hp : 0 < h) (mm : m = 8*h)
    (large : 2 <= Real.log N) (size : h <= N) (bt : Membership.mem (range (blocks N h)) t) :
    univ.sum (fun i : ZMod m => Norm.norm (coeff h t i)^2) <=
      m * (2*Real.log N)^2 := by
  have tn : h*t <= 2*N := by
    have cap : t <= 2*N/h := Nat.le_of_lt_succ (mem_range.mp bt)
    exact (Nat.mul_le_mul_left h cap).trans (Nat.mul_div_le _ _)
  have np : 0 < N := hp.trans_le size
  have lg : Real.log (4*N : Nat) <= 2*Real.log N := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    rw [show (4 : Real) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)]
  have le (i : ZMod m) : Norm.norm (coeff h t i) <= 2*Real.log N := by
    unfold coeff
    dsimp only
    split
    next hi =>
      have p1 : 1 <= h*t-4*h+i.val := hi.2.one_lt.le
      have p4 : h*t-4*h+i.val <= 4*N := by have := hi.1; omega
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Real.log_nonneg (by exact_mod_cast p1))]
      exact (Real.log_le_log (by exact_mod_cast (show 0 < h*t-4*h+i.val by omega))
        (by exact_mod_cast p4)).trans lg
    next => rw [norm_zero]; linarith
  have energy_le (i : ZMod m) : Norm.norm (coeff h t i)^2 <= (2*Real.log N)^2 := by
    gcongr
    exact le i
  simpa only [card_univ, ZMod.card, nsmul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun i _ => energy_le i)

end Young.PrimeOrders.Removal
