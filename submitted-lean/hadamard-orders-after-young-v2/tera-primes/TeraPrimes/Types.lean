import TeraPrimes.Nil

/-! Arithmetic classes of T Definition 4.1. The parameter R is the
reciprocal of delta. Only agreement on the interval is required. -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

abbrev Arith := Nat -> Complex

def convolution (a b : Arith) (n : Nat) : Complex :=
  n.divisors.sum fun d => a d * b (n / d)

def agrees (I : Finset Int) (f : Weight) (g : Arith) : Prop :=
  forall n, n IN I -> f n = g n.toNat

def supported (a : Arith) (A B : Real) : Prop :=
  forall d, 0 < d -> Ne (a d) 0 -> A <= (d : Real) /\ (d : Real) <= B

def moment (m : Nat) (a : Arith) (R : Real) : Prop :=
  forall Y : Nat, (Icc 1 Y).sum (fun d => Norm.norm (a d) ^ m) <= R * Y

/-- T Section 2. Start each of the q residue classes at its first
positive member. The sup norm and all successive differences
are charged separately in each class. -/
def variation (q : Nat) (b : Arith) (R : Real) : Prop :=
  exists U : Nat -> Real, (Icc 1 q).sum U <= R /\
  forall a, a IN Icc 1 q -> forall i N : Nat,
    Norm.norm (b (a + i*q)) + (range N).sum (fun j =>
      Norm.norm (b (a + (j+1)*q) - b (a+j*q))) <= U a

def TypeI (I : Finset Int) (X R : Real) (f : Weight) : Prop :=
  exists a b, agrees I f (convolution a b) /\ supported a 1 (R * X ^ (5/8 : Real)) /\
    moment 2 a R /\ exists q : Nat, 1 <= q /\ (q : Real) <= R /\ variation q b R

def TypeI2 (I : Finset Int) (X R : Real) (f : Weight) : Prop :=
  exists a b c, agrees I f (convolution (convolution a b) c) /\
    supported a 1 (R * X ^ (7/16 : Real)) /\ moment 2 a R /\
    exists q : Nat, 1 <= q /\ (q : Real) <= R /\ variation q b R /\ variation q c R

def TypeII (I : Finset Int) (X R : Real) (f : Weight) : Prop :=
  exists a b, agrees I f (convolution a b) /\
    supported a (X ^ (3/8 : Real) / R) (R * X ^ (5/8 : Real)) /\
    moment 2 a R /\ moment 4 b (R ^ 2)

def keep (w : Real) (d : Nat) : Prop :=
  d.primeFactors SUB primes w /\ d.primeFactors.card <= depth w /\ dprod d.primeFactors = d

instance (w : Real) (d : Nat) : Decidable (keep w d) := by unfold keep; infer_instance

def brunCoeff (w : Real) (d : Nat) : Complex :=
  if keep w d then (coefficient w : Complex) * (-1) ^ d.primeFactors.card else 0

theorem brun_expansion {n : Int} (hn : 0 < n) (w : Real) :
    (trunc w n : Complex) = convolution (brunCoeff w) (fun _ => 1) n.toNat := by
  let T := (primes w).powerset.filter (fun B => B.card <= depth w)
  let U := n.toNat.divisors.filter (keep w)
  let D := T.filter fun B => Dvd.dvd (dprod B) n.toNat
  have prime {B : Finset Nat} (hB : B IN T) : forall p, p IN B -> p.Prime :=
    fun p hp => prime_mem ((mem_powerset.mp (mem_filter.mp hB).1) hp)
  have hm (B : Finset Nat) (hB : B IN T) : B.card IN range (depth w + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hB).2)
  have tr : trunc w n = coefficient w * D.sum (fun B => (-1 : Real) ^ B.card) := by
    unfold trunc D
    rw [sum_filter, <- sum_fiberwise_of_maps_to hm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have h : T.filter (fun B => B.card = j) = powersetCard j (primes w) := by
      ext B
      simp only [T, mem_filter, mem_powersetCard, mem_powerset]
      have := mem_range.mp hj
      exact Iff.intro (fun h => And.intro h.1.1 h.2) (fun h =>
        And.intro (And.intro h.1 (by omega)) h.2)
    rw [h, Finset.mul_sum]
    refine sum_congr rfl fun B hb => ?_
    rw [(mem_powersetCard.mp hb).2]
    split <;> simp
  have hd (B : Finset Nat) (hB : B IN D) : keep w (dprod B) := by
    have H := (mem_filter.mp hB).1
    unfold keep
    rw [dprod_factors (prime H)]
    exact And.intro (mem_powerset.mp (mem_filter.mp H).1)
      (And.intro (mem_filter.mp H).2 rfl)
  have eq : convolution (brunCoeff w) (fun _ => 1) n.toNat =
      U.sum (fun d => (coefficient w : Complex) * (-1) ^ d.primeFactors.card) := by
    simp [convolution, brunCoeff, U, sum_filter]
  rw [tr, eq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_bij' (fun B _ => dprod B) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  next =>
    intro B hB
    exact mem_filter.mpr (And.intro
      (Nat.mem_divisors.mpr (And.intro (mem_filter.mp hB).2 (by omega))) (hd B hB))
  next =>
    intro d h
    have h1 := (mem_filter.mp h).2
    refine mem_filter.mpr (And.intro (mem_filter.mpr (And.intro
      (mem_powerset.mpr h1.1) h1.2.1)) ?_)
    rw [h1.2.2]
    exact (Nat.mem_divisors.mp (mem_filter.mp h).1).1
  next => exact fun B hB => dprod_factors (prime (mem_filter.mp hB).1)
  next => exact fun d hd => (mem_filter.mp hd).2.2.2
  next =>
    intro B hB
    simp [dprod_factors (prime (mem_filter.mp hB).1)]

theorem brun_support {X w N R : Real} (h : Room X w N) (hr : 1 <= R) :
    supported (brunCoeff w) 1 (R * X ^ (5/8 : Real)) := by
  intro d hd hn
  refine And.intro (by exact_mod_cast hd) ?_
  have hk : keep w d := by by_contra h; simp [brunCoeff, h] at hn
  have h0 : 1 <= w := by linarith [h.hw]
  have xp : 1 <= X := by linarith [h.hx]
  calc
    (d : Real) = (dprod d.primeFactors : Real) := by rw [hk.2.2]
    _ <= d.primeFactors.prod (fun _ => w) := by
      rw [dprod, Nat.cast_prod]
      gcongr with p hp
      exact (Nat.le_floor_iff (by linarith : 0 <= w)).mp
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hk.1 hp)).1))
    _ = w ^ d.primeFactors.card := prod_const _
    _ <= w ^ (2 * (depth w + 1) + 20) := by have := hk.2.1; gcongr; omega
    _ <= X ^ (1/12 : Real) := h.hsize
    _ <= X ^ (5/8 : Real) := rpow_le_rpow_of_exponent_le xp (by norm_num)
    _ <= _ := le_mul_of_one_le_left (by have := h.hx; positivity) hr

theorem brun_moment {w R : Real} (h : coefficient w ^ 2 <= R) :
    moment 2 (brunCoeff w) R := by
  intro Y
  calc
    _ <= (Icc 1 Y).sum (fun _ => R) := by
      refine sum_le_sum fun d _ => ?_
      unfold brunCoeff
      split
      next => simpa [_root_.norm_mul, Complex.norm_real, abs_of_nonneg (coeff_nonneg w)] using h
      next => simpa using (sq_nonneg _).trans h
    _ = _ := by simp [Nat.card_Icc, mul_comm]

theorem brun_type {e a : Real} (he : 0 < e) (ha : 0 < a) :
    large X, forall I, Window e X I ->
      TypeI I X (scale X a) (complexify (trunc (cutoff X))) := by
  filter_upwards [room_large, eventually_ge_atTop 6, log_large 30, log_pow_scale ha 10,
    scale_large ha 1] with X hroom hx hl hr h1
  intro I hi
  have rm := hroom _ (hi.long he (by linarith))
  let w := cutoff X
  have hw : 3 <= w := rm.hw
  have hfl : (1 : Real) <= Nat.floor w := by
    exact_mod_cast Nat.le_floor (show ((1 : Nat) : Real) <= w by norm_num; linarith)
  have hlog : log (Nat.floor w) <= log X := by
    exact log_le_log (by linarith) ((Nat.floor_le (by linarith : 0 <= w)).trans rm.htop)
  have h2 := log_nonneg hfl
  have hc : coefficient w <= log X ^ 5 := by
    refine (coeff_le hw).trans ?_
    have ht : exp 1 <= log X := by linarith [exp_one_lt_d9]
    have h' : 1 + log (Nat.floor w) <= 2 * log X := by linarith
    calc
      _ <= log X * (2 * log X) ^ 3 := by gcongr
      _ <= log X ^ 5 := by
        nlinarith [mul_nonneg (show 0 <= log X - 8 by linarith) (show 0 <= log X ^ 4 by positivity)]
  refine Exists.intro (brunCoeff w) (Exists.intro (fun _ => 1)
    (And.intro ?_ (And.intro (brun_support rm h1) (And.intro (brun_moment ?_) ?_))))
  next =>
    intro n hn
    exact brun_expansion (by exact_mod_cast (show 0 < (n : Real) by linarith [(hi.inside n hn).1])) _
  next =>
    refine le_trans ?_ hr
    have := coeff_nonneg w
    rw [show (10 : Nat) = 5 * 2 by decide, pow_mul]
    gcongr
  next =>
    refine Exists.intro 1 (And.intro le_rfl (And.intro (by simpa using h1) ?_))
    exact Exists.intro (fun _ => 1) (And.intro (by simpa using h1) (by simp))

end TeraPrimes
