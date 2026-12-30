import TeraPrimes.Growth

open Finset Real Review.Lemma1 Teravainen Young.FM Young.FM.Bonf
noncomputable section
namespace TeraPrimes

variable {X w N : Real}

theorem Room.error (h : Room X w N) {P : Finset Nat} (hP : P SUB primes w)
    {Y : Real} (hy : 0 <= Y) (hyN : Y <= N) :
    coefficient w * (2 * Y * tail P (depth w) + cost P (depth w)) <= N / w ^ 2 := by
  have hw := h.hw
  have hp : 0 < w := by linarith
  have hn := h.pos
  have ht : 0 <= tail P (depth w) := by
    unfold tail density
    positivity
  have he : 0 <= cost P (depth w) := by unfold cost; positivity
  have hc : w ^ (2 * (depth w + 1)) * w ^ 7 <= N := by
    rw [<- pow_add]
    refine le_trans ?_ h.sieve
    have h1 : 1 <= w := by linarith
    gcongr
    omega
  have hu : 2 <= w ^ 5 := by
    calc
      2 <= (3 : Real) ^ 5 := by norm_num
      _ <= _ := by gcongr
  calc
    _ <= w ^ 4 * (2 * N * (1 / w ^ 12) + w ^ (2 * (depth w + 1))) := by
      have := coeff_crude hw
      have := cost_bound hw hP (depth w)
      have := tail_bound hw hP
      gcongr
    _ = (2 * N / w ^ 5 + w ^ (2 * (depth w + 1)) * w ^ 7) / w ^ 3 := by
      field_simp
    _ <= (N + N) / w ^ 3 := by
      have ht' : 2 * N / w ^ 5 <= N := by
        field_simp
        nlinarith
      gcongr
    _ <= N / w ^ 2 := by
      field_simp
      nlinarith

theorem Room.model (h : Room X w N) {r a : Nat} (hr : 0 < r) (hrw : (r : Real) <= w)
    (ha : a.Coprime r) (y z : Nat) (hlen : ((interval y z).card : Real) <= N) :
    |(slice y z r a).sum (Teravainen.model w) - ((interval y z).card : Real) / r.totient| <=
      N / w ^ 2 := by
  have hr1 : (1 : Real) <= r := by exact_mod_cast hr
  exact (model_estimate hr hrw ha y z (depth w)).trans (h.error
    (fun _ hp => sift_mem hp) (by positivity) ((div_le_self (by positivity) hr1).trans hlen))

/-- The inner sum is over distinct squarefree divisors. -/
def trunc (w : Real) (n : Int) : Real :=
  coefficient w * ((range (depth w + 1)).sum fun j =>
    (-1 : Real) ^ j * ((powersetCard j (primes w)).sum fun B =>
      if Dvd.dvd (dprod B) n.toNat then (1 : Real) else 0))

theorem trunc_point (w : Real) (n : Int) :
    |model w n - trunc w n| <= coefficient w *
      ((powersetCard (depth w + 1) (primes w)).sum fun B =>
        if forall p, p IN B -> bad p n then (1 : Real) else 0) := by
  let m := ((primes w).filter fun p => bad p n).card
  have ha : (forall p, p IN primes w -> Not (bad p n)) <-> m = 0 := by
    simp [m, filter_eq_empty_iff]
  have hb (j : Nat) :
      ((powersetCard j (primes w)).sum fun B =>
        if Dvd.dvd (dprod B) n.toNat then (1 : Real) else 0) = (m.choose j : Real) := by
    refine Eq.trans ?_ (card_sub_bad (primes w) bad n j)
    refine sum_congr rfl fun B hB => ?_
    have h := all_bad (B := B) (fun p hp => prime_mem ((mem_powersetCard.mp hB).1 hp)) n
    simp only [h]
  rw [model_eq, trunc, <- mul_sub, abs_mul, abs_of_nonneg (coeff_nonneg w), card_sub_bad]
  simp_rw [ha, hb]
  exact mul_le_mul_of_nonneg_left (bonf_point m (depth w)) (coeff_nonneg w)

theorem count_all (y z : Nat) {B : Finset Nat} (hb : forall p, p IN B -> p.Prime) :
    (cnt (interval y z) bad B : Real) <=
      ((interval y z).card : Real) * B.prod density + 1 := by
  have h := count_crt y z 0 1 (by decide) hb (Nat.coprime_one_left _)
  have he : slice y z 1 0 = interval y z := by simp [slice, Nat.mod_one]
  rw [he, Nat.cast_one, div_one] at h
  linarith [(abs_le.mp h).2]

theorem trunc_bound {y z : Nat} (h : Room X w ((interval y z).card : Real)) :
    (interval y z).sum (fun n => |model w n - trunc w n|) <=
      ((interval y z).card : Real) / w ^ 2 := by
  let I := interval y z
  let P := primes w
  let K := depth w
  let N : Real := I.card
  have hn := h.pos
  have hs : 0 <= P.sum density := by unfold density; positivity
  have ht := esymm_le P density (fun p _ => by unfold density; positivity) (K + 1)
  refine le_trans (sum_le_sum (fun n _ => trunc_point w n)) ?_
  rw [<- Finset.mul_sum, sum_comm]
  simp_rw [sum_boole]
  refine le_trans ?_ (h.error (P := P) le_rfl (Y := N) hn.le le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (coeff_nonneg _)
  calc
    _ <= (powersetCard (K + 1) P).sum (fun B => N * B.prod density + 1) := by
      refine sum_le_sum fun B hb => ?_
      exact count_all y z (fun p hp => prime_mem ((mem_powersetCard.mp hb).1 hp))
    _ <= _ := by
      rw [sum_add_distrib, <- Finset.mul_sum]
      refine add_le_add ?_ ?_
      next =>
        have hN : 0 < N := hn
        refine (mul_le_mul_of_nonneg_left ht hN.le).trans ?_
        unfold tail
        have h1 := one_le_exp hs
        have h0 : 0 <= (P.sum density) ^ (K + 1) / ((K + 1).factorial : Real) := by positivity
        exact mul_le_mul (by linarith : N <= 2 * N) (le_mul_of_one_le_right h0 h1) h0 (by positivity)
      next =>
        unfold cost
        exact single_le_sum (f := fun j => (powersetCard j P).sum fun _ => (1 : Real))
          (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_self (K + 1)))

end TeraPrimes
