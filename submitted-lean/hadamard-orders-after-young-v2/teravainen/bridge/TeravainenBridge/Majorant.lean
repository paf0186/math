import TeravainenBridge.Packets
import TeravainenBridge.Divisors

/-! Pointwise and initial interval bounds for each subproduct of
arXiv:2204.03754v4, (4.12). -/

open Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

variable {m : Nat} {X Z : Real} (b : Blocks X m) (S : Finset (Fin m))

theorem Blocks.support (hy : b.Y <= 3 * X) {n : Nat} (hn : Ne ((S.prod b.f) n) 0) :
    (n : Real) <= 2^20 * 3 * X := by
  have hlo : S.prod b.L <= b.Y := by
    have hp (T : Finset (Fin m)) : 1 <= T.prod b.L := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert j T hj ih =>
        rw [prod_insert hj]
        exact one_le_mul_of_one_le_of_one_le (b.lengths j).1 ih
    unfold Blocks.Y
    rw [<- prod_sdiff (subset_univ S)]
    exact le_mul_of_one_le_left (prod_pos (fun i _ => b.pos i)).le (hp _)
  have hx := (prod_pos (s := S) (fun i _ => b.pos i)).trans_le (hlo.trans hy)
  have hc : S.card <= 20 := (card_le_univ S).trans (by simpa using b.count)
  rw [mul_assoc]
  refine (b.range_prod S n hn).2.trans ?_
  exact mul_le_mul (by gcongr; norm_num) (hlo.trans hy) (prod_pos (fun i _ => b.pos i)).le
    (by positivity)

theorem Blocks.factor_bound (hz : 1 <= Z) (i : Fin m) {n : Nat}
    (hn : 0 < n) (hu : (n:Real) <= Z) :
    Norm.norm (asArith (b.f i) n) <= 1 + Real.log Z := by
  have hl := Real.log_nonneg hz
  have hp : (1:Real) <= n := by exact_mod_cast (show 1 <= n from hn)
  rw [b.value]
  unfold TeraPrimes.block
  split
  next =>
    cases b.a i with
    | one => simpa using hl
    | log =>
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp)]
      linarith [Real.log_le_log (by linarith : 0 < (n:Real)) hu]
    | mu =>
      rw [Complex.norm_intCast]
      have h := ArithmeticFunction.abs_moebius_le_one (n := n)
      have h' : |(ArithmeticFunction.moebius n : Real)| <= 1 := by exact_mod_cast h
      linarith
  next => rw [norm_zero]; linarith

theorem Blocks.bound (hz : 1 <= Z) {n : Nat} (hn : 0 < n) (hu : (n:Real) <= Z) :
    Norm.norm (asArith (S.prod b.f) n) <= ((1 + Real.log Z) * tau n) ^ S.card := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    simp only [prod_empty, asArith, ArithmeticFunction.one_apply, card_empty, pow_zero]
    split <;> simp
  | @insert i S hi ih =>
    have hl := Real.log_nonneg hz
    have hp : 0 <= 1 + Real.log Z := by linarith
    rw [prod_insert hi, convolve, TeraPrimes.convolution, card_insert_of_notMem hi]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ <= n.divisors.sum (fun _ => (1 + Real.log Z) *
          ((1 + Real.log Z) * tau n) ^ S.card) := by
        refine sum_le_sum fun d hd => ?_
        have hd' := Nat.divisor_le hd
        have hq : n/d IN n.divisors := Nat.mem_divisors.mpr (And.intro
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)) hn.ne')
        have hq' := Nat.divisor_le hq
        have ht := tau_mono hn (Nat.mem_divisors.mp hq).1
        have hn' := b.factor_bound hz i (Nat.pos_of_mem_divisors hd)
          ((Nat.cast_le.mpr hd').trans hu)
        have hj := ih (Nat.pos_of_mem_divisors hq) ((Nat.cast_le.mpr hq').trans hu)
        rw [_root_.norm_mul]
        refine (mul_le_mul hn' hj (norm_nonneg _) hp).trans ?_
        unfold tau at *
        gcongr
      _ = _ := by rw [sum_const, nsmul_eq_mul, pow_succ]; unfold tau; ring

theorem Blocks.power_bound (hz : 1 <= Z) {n r : Nat} (hn : 0 < n) (hu : (n:Real) <= Z)
    (hr : r <= 4) :
    Norm.norm (asArith (S.prod b.f) n) ^ r <= (1 + Real.log Z) ^ 80 * tau n ^ 80 := by
  have h0 : 1 <= (1 + Real.log Z) * tau n :=
    one_le_mul_of_one_le_of_one_le (by linarith [Real.log_nonneg hz]) (tau_pos hn)
  have hc : S.card <= 20 := (card_le_univ S).trans (by simpa using b.count)
  have hh : S.card * r <= 80 := (Nat.mul_le_mul hc hr)
  have h := b.bound S hz hn hu
  rw [<- mul_pow]
  calc
    _ <= (((1 + Real.log Z) * tau n) ^ S.card) ^ r := by gcongr
    _ <= _ := by rw [<- pow_mul]; gcongr

private theorem prefix_sum {f : Nat -> Real} (Y : Nat) (r : Nat) (hz : 1 <= Z)
    (h : forall n : Nat, 0 < n -> (n:Real) <= Z ->
      f n <= (1 + Real.log Z) ^ r * tau n ^ r)
    (hu : forall n : Nat, 0 < n -> Z < (n:Real) -> f n = 0) :
    (Icc 1 Y).sum f <= ((1 + Real.log Z) ^ r * (1 + Real.log Z) ^ (2^r : Nat)) * Y := by
  have hp : 0 <= 1 + Real.log Z := by linarith [Real.log_nonneg hz]
  let D := Ioc 0 (Nat.floor Z)
  let E := (Icc 1 Y).filter fun d => d IN D
  have hE : E SUB D := fun {_} hi => (mem_filter.mp hi).2
  have he : (Icc 1 Y).sum f = E.sum f := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro n hn hne
    have hn' : 0 < n := (mem_Icc.mp hn).1
    apply hu n hn'
    by_contra! hn''
    exact hne (mem_filter.mpr (And.intro hn (mem_Ioc.mpr (And.intro hn' (Nat.le_floor hn'')))))
  let g := fun i => tau i ^ r / i
  have hg (i : Nat) : 0 <= g i := by unfold g tau; positivity
  rw [he]
  calc
    _ <= (1 + Real.log Z) ^ r * (E.sum g * Y) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn1 := mem_Icc.mp (mem_filter.mp hn).1
      have hn2 := mem_Ioc.mp (hE hn)
      have hn3 := (Nat.le_floor_iff (by linarith : 0 <= Z)).mp hn2.2
      refine (h n hn2.1 hn3).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp r))
      have hp' : (n:Real) > 0 := by exact_mod_cast hn2.1
      calc
        tau n ^ r = g n * n := by unfold g; field_simp
        _ <= _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn1.2) (hg n)
    _ <= _ := by
      rw [mul_assoc]
      have hh : E.sum g <= (1 + Real.log Z) ^ (2^r : Nat) :=
        (sum_le_sum_of_subset_of_nonneg hE (fun i _ _ => hg i)).trans
          (harmonic r _ hz (Nat.floor_le (by linarith)))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
        (pow_nonneg hp _)

theorem Blocks.prefix (hz : 1 <= Z) (he : Z = 2^20 * 3 * X) (hy : b.Y <= 3*X)
    {r : Nat} (hr0 : 0 < r) (hr : r <= 4) (Y : Nat) :
    (Icc 1 Y).sum (fun d => Norm.norm (asArith (S.prod b.f) d) ^ r) <=
      ((1 + Real.log Z) ^ 80 * (1 + Real.log Z) ^ (2^80 : Nat)) * Y := by
  apply prefix_sum Y 80 hz
  next => intro n hn hu; exact b.power_bound S hz hn hu hr
  next =>
    intro n _ hh
    have h0 : (S.prod b.f) n = 0 := by
      by_contra h
      exact hh.not_ge ((b.support S hy h).trans_eq he.symm)
    simp [asArith, h0, hr0.ne']

end Teravainen.Identity
