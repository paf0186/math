import TeravainenBridge.Ranges

/-! The variation estimates for the distinguished factors of
arXiv:2204.03754v4, proof of Lemma 4.3, (4.12). -/

open Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

private theorem varying {R : Real} (g : Arith) (v : Nat -> Real)
    (h : forall n, 1 <= n -> Norm.norm (g n) <= v n /\ v n <= R/2)
    (ht : forall n, 1 <= n -> Norm.norm (g (n+1) - g n) <= v (n+1) - v n) :
    variation 1 g R := by
  refine Exists.intro (fun _ => R) (And.intro (by simp) ?_)
  intro a ha i N
  have he : a = 1 := by simpa using ha
  subst a
  simp only [mul_one]
  have hh := (h (1+i) (by omega)).1.trans (h (1+i) (by omega)).2
  calc
    _ <= R/2 + (range N).sum (fun j => v (1+(j+1)) - v (1+j)) := by
      refine add_le_add hh (sum_le_sum fun j _ => ?_)
      simpa only [add_assoc] using ht (1+j) (by omega)
    _ <= R := by
      rw [sum_range_sub (fun j => v (1+j)), add_zero]
      linarith [(h (1+N) (by omega)).2, (h 1 le_rfl).1, norm_nonneg (g 1)]

private theorem restricted {R U L : Real} (f : Nat -> Real)
    (hr : 0 <= R) (hf : forall n, 1 <= n -> 0 <= f n)
    (hu : forall n : Nat, 1 <= n -> (n : Real) <= U -> 2 * f n <= R/2)
    (hm : forall n, 1 <= n -> f n <= f (n+1)) :
    variation 1 (fun n => if L < (n : Real) /\ (n : Real) <= U then (f n : Complex) else 0) R := by
  let g := fun n : Nat => if L < (n : Real) then f n else 0
  let v := fun n : Nat => if (n : Real) <= U then g n else R/2
  have h1 (n : Nat) (hn : 1 <= n) : 0 <= g n := by
    unfold g
    split
    next => exact hf n hn
    next => exact le_rfl
  have h2 (n : Nat) (hn : 1 <= n) (hnu : (n : Real) <= U) : 2 * g n <= R/2 := by
    unfold g
    split
    next => exact hu n hn hnu
    next => linarith
  have h3 (n : Nat) (hn : 1 <= n) : g n <= g (n+1) := by
    by_cases h : L < (n : Real)
    next =>
      have h' : L < ((n+1 : Nat) : Real) := by push_cast; linarith
      simp only [g, ite_eq_left h, ite_eq_left h']
      exact hm _ hn
    next => simpa only [show g n = 0 by simp [g, h]] using h1 (n+1) (by omega)
  have he (n : Nat) : (if L < (n : Real) /\ (n : Real) <= U then (f n : Complex) else 0) =
      if (n : Real) <= U then (g n : Complex) else 0 := by
    by_cases h : (n : Real) <= U <;> by_cases h' : L < (n : Real) <;> simp [g, h, h']
  simp_rw [he]
  apply varying _ v
  next =>
    intro n hn
    by_cases h : (n : Real) <= U
    next =>
      simp only [v, ite_eq_left h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h1 n hn)]
      exact And.intro le_rfl (by linarith [h2 n hn h])
    next => simp [v, h]; linarith
  next =>
    intro n hn
    by_cases h : ((n+1 : Nat) : Real) <= U
    next =>
      have h' : (n : Real) <= U := by push_cast at h; linarith
      simp only [v, ite_eq_left h, ite_eq_left h', <- Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (h3 n hn)), le_refl]
    next =>
      by_cases h' : (n : Real) <= U
      next =>
        simp only [v, ite_eq_right h, ite_eq_left h', zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (h1 n hn)]
        linarith [h2 n hn h']
      next => simp only [v, ite_eq_right h, ite_eq_right h', sub_self, norm_zero, le_refl]

theorem Blocks.variation_bound {X R : Real} {m : Nat} (b : Blocks X m)
    (h : Blocks.Large X R b.Y) (hr : 8 * Real.log X <= R)
    {i : Fin m} (hi : 3/16 <= b.alpha i) : variation 1 (asArith (b.f i)) R := by
  have hr' : 0 <= R := by linarith [h.hr]
  have hL : b.L i <= b.Y := by
    unfold Blocks.Y
    rw [<- Finset.prod_erase_mul _ b.L (mem_univ i)]
    have hp (s : Finset (Fin m)) : 1 <= s.prod b.L := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [prod_insert hj]
        exact one_le_mul_of_one_le_of_one_le (b.lengths j).1 ih
    exact le_mul_of_one_le_left (b.pos i).le (hp _)
  have hn := b.not_mu h hi
  rw [b.value]
  cases ha : b.a i with
  | mu => exact False.elim (hn ha)
  | one =>
    unfold block
    simpa only [Complex.ofReal_one] using restricted (U := b.U i) (L := b.L i) (fun _ => 1) hr'
      (fun _ _ => zero_le_one) (fun _ _ _ => by linarith [h.x]) (fun _ _ => le_rfl)
  | log =>
    apply restricted (U := b.U i) (L := b.L i) (fun n => Real.log n) hr'
    next => intro n hh; exact Real.log_nonneg (by exact_mod_cast hh)
    next =>
      intro n hh hy
      have hp : 0 < (n : Real) := by exact_mod_cast (show 0 < n from hh)
      have hh' := Real.log_le_log hp (hy.trans ((b.lengths i).2.2.trans
        (mul_le_mul_of_nonneg_left hL (by norm_num))))
      rw [Real.log_mul (by norm_num) (by linarith [h.hy])] at hh'
      linarith [Real.log_two_lt_d9, h.hi, h.x]
    next =>
      intro n hh
      exact Real.log_le_log (by exact_mod_cast (show 0 < n from hh) : 0 < (n : Real)) (by push_cast; linarith)

end Teravainen.Identity
