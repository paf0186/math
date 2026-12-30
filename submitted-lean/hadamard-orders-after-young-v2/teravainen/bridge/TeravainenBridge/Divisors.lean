import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TeraPrimes.Arithmetic

/-! Short interval divisor moments with a nonoptimal power of the
logarithm. This suffices for the use of Shiu's bound in the proof
of arXiv:2610.03707v2, Lemma 6.6. -/

open Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

abbrev tau (n : Nat) : Real := n.divisors.card

theorem tau_pos {n : Nat} (hn : 0 < n) : 1 <= tau n := by
  exact_mod_cast (show 1 <= n.divisors.card from
    card_pos.mpr (Exists.intro n (Nat.mem_divisors.mpr (And.intro (dvd_refl _) hn.ne'))))

theorem tau_mono {m n : Nat} (hn : 0 < n) (h : Dvd.dvd m n) : tau m <= tau n := by
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' h)

theorem tau_mul (a b : Nat) : tau (a*b) <= tau a * tau b := by
  exact_mod_cast Nat.card_divisors_mul_le a b

theorem tau_prime {p : Nat} (hp : Nat.Prime p) : tau p = 2 := by
  unfold tau
  have he : p.divisors = {1, p} := by
    ext i
    simp [Nat.mem_divisors, hp.ne_zero, (Nat.dvd_prime hp)]
  rw [he, card_pair hp.one_lt.ne]
  norm_num

/-- Take a maximal divisor a at most N. If the cofactor is nontrivial,
removing any one of its primes leaves another divisor at most N. -/
theorem small_divisor {n N : Nat} (hn : 0 < n) (hu : n <= N^2) :
    exists d : Nat, 0 < d /\ d <= N /\ Dvd.dvd d n /\ tau n <= 2 * tau d ^ 2 := by
  have hN : 1 <= N := by
    by_contra! h
    have hz : N = 0 := by omega
    simp [hz] at hu
    omega
  let D := n.divisors.filter fun i => i <= N
  have h1 : 1 IN D :=
    mem_filter.mpr (And.intro (Nat.mem_divisors.mpr (And.intro (one_dvd _) hn.ne')) hN)
  cases Finset.exists_max_image D id (Exists.intro 1 h1) with | intro a ha =>
  have ha' := mem_filter.mp ha.1
  have hap := Nat.pos_of_mem_divisors ha'.1
  cases (Nat.mem_divisors.mp ha'.1).1 with | intro c hc =>
  by_cases h : c = 1
  next =>
    rw [h, mul_one] at hc
    subst n
    exact Exists.intro a (And.intro hap (And.intro ha'.2 (And.intro (dvd_refl _)
      (by nlinarith [tau_pos hap]))))
  cases Nat.exists_prime_and_dvd h with | intro p hp =>
  cases hp.2 with | intro b hb =>
  have he : n = a*p*b := by rw [hc, hb, mul_assoc]
  have hd : Dvd.dvd (a*p) n := Dvd.intro b he.symm
  have haN : N < a*p := by
    by_contra! hh
    have hmem : a*p IN D := mem_filter.mpr
      (And.intro (Nat.mem_divisors.mpr (And.intro hd hn.ne')) hh)
    exact (show a < a*p by nlinarith [hp.1.one_lt]).not_ge (ha.2 _ hmem)
  have hbN : b <= N := by
    by_contra! hb'
    exact hu.not_gt (by rw [he, pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt haN hb')
  have hbp : 0 < b := Nat.pos_of_dvd_of_pos (by rw [he]; exact dvd_mul_left _ _) hn
  have ht : tau n <= 2 * tau a * tau b := by
    rw [he]
    refine (tau_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (by linarith [tau_pos hbp]))
    simpa [tau_prime hp.1, mul_comm] using tau_mul a p
  rcases le_total (tau a) (tau b) with h | h
  next =>
    exact Exists.intro b (And.intro hbp (And.intro hbN (And.intro
      (by rw [he]; exact dvd_mul_left _ _) (by nlinarith [tau_pos hbp]))))
  next =>
    exact Exists.intro a (And.intro hap (And.intro ha'.2 (And.intro
      (Nat.mem_divisors.mp ha'.1).1 (by nlinarith [tau_pos hap]))))

theorem harmonic (r N : Nat) {Z : Real} (hz : 1 <= Z) (hn : (N:Real) <= Z) :
    (Ioc 0 N).sum (fun d => tau d ^ r / d) <= (1 + log Z) ^ (2^r : Nat) := by
  refine le_trans ?_ (ArithmeticFunction.sum_Ioc_card_divisors_pow_div_le_one_add_log_pow r hz)
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (Nat.le_floor hn))
    (fun _ _ _ => by positivity)

theorem short_divisors (r y z : Nat) {Z : Real} (hz : 1 <= Z)
    (hN : ((interval y z).card : Real) <= Z)
    (hu : forall n, n IN interval y z -> n.toNat <= (interval y z).card ^ 2) :
    (interval y z).sum (fun n => tau n.toNat ^ r) <=
      (interval y z).card * (2^(r+1) * (1 + log Z) ^ (2^(2*r) : Nat)) := by
  let N := (interval y z).card
  let w := fun d => (2 : Real)^r * tau d ^ (2*r)
  have hp (d : Nat) : 0 <= w d := by unfold w tau; positivity
  have hb (n : Int) (hn : n IN interval y z) : tau n.toNat ^ r <=
      (Ioc 0 N).sum (fun d => if n.toNat % d = 0 % d then w d else 0) := by
    have hn' : 0 < n.toNat := by
      rw [interval, mem_Ioc] at hn
      omega
    cases small_divisor hn' (hu n hn) with | intro d hd =>
    have hd' : d IN Ioc 0 N := mem_Ioc.mpr (And.intro hd.1 hd.2.1)
    refine le_trans ?_ (single_le_sum (f := fun d => if n.toNat % d = 0 % d then w d else 0)
      (fun i _ => by split <;> first | exact hp i | exact le_rfl) hd')
    rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd hd.2.2.1, ite_eq_left rfl]
    have h : tau n.toNat ^ r <= (2 * tau d ^ 2)^r := by
      have := hd.2.2.2
      unfold tau at *
      gcongr
    simpa only [w, mul_pow, pow_mul] using h
  refine (sum_le_sum hb).trans ?_
  rw [sum_comm]
  have he := harmonic (2*r) N hz hN
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity : (0:Real) <= 2^(r+1))) (Nat.cast_nonneg (interval y z).card))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [<- sum_filter, sum_const, nsmul_eq_mul]
  have hd' := mem_Ioc.mp hd
  have dp : 0 < (d : Real) := by exact_mod_cast hd'.1
  have hdN : (d : Real) <= (interval y z).card := by exact_mod_cast hd'.2
  have h1 : 1 <= ((interval y z).card : Real) / d := by field_simp; exact hdN
  have hc := (abs_le.mp (slice_count y z d 0 hd'.1)).2
  have hc' : ((slice y z d 0).card : Real) <= 2 * (((interval y z).card : Real) / d) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hc' (hp d)).trans (le_of_eq (by
    unfold w
    rw [pow_succ]
    ring))

end Teravainen.Identity
