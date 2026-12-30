import TeravainenBridge.Products

/-! Support ranges in arXiv:2204.03754v4, proof of Lemma 4.3. -/

open Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity.Blocks

variable {m : Nat} {X R : Real} (b : Blocks X m) {S : Finset (Fin m)}

structure Large (X R Y : Real) : Prop where
  hx : 1 < X
  hy : 1 < Y
  hr : 1 <= R
  x : 1000 <= Real.log X
  r : 30 <= Real.log R
  lo : Real.log X - 20 <= Real.log Y
  hi : Real.log Y <= Real.log X + 3

theorem large_of_bounds (hx : 1 < X) (hl : 1000 <= Real.log X) (hr : 1 <= R) (hr' : 30 <= Real.log R)
    (h : X / 2^20 <= b.Y /\ b.Y <= 3*X) : Large X R b.Y := by
  have xp : 0 < X := by linarith
  have yp : 0 < b.Y := lt_of_lt_of_le (by positivity) h.1
  have h1 := Real.log_le_log (by positivity) h.1
  rw [Real.log_div xp.ne' (by norm_num), Real.log_pow] at h1
  norm_num at h1
  have lo : Real.log X - 20 <= Real.log b.Y := by linarith [Real.log_two_lt_d9]
  have hi := Real.log_le_log yp h.2
  rw [Real.log_mul (by norm_num) xp.ne'] at hi
  have hy := (Real.log_lt_log_iff (by norm_num : (0:Real) < 1) yp).mp
    (by rw [Real.log_one]; linarith : Real.log 1 < Real.log b.Y)
  exact Large.mk hx hy hr hl hr' lo (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 3)])

theorem log_sum (h : Large X R b.Y) (S : Finset (Fin m)) :
    Real.log (S.prod b.L) = S.sum b.alpha * Real.log b.Y := by
  unfold alpha
  rw [<- Finset.sum_div, Real.log_prod (fun i _ => (b.pos i).ne')]
  have := Real.log_pos h.hy
  field_simp

theorem upper (h : Large X R b.Y) {r : Real} (hr : 0 <= r) (hr' : r <= 1)
    (hs : S.sum b.alpha <= r) {n : Nat} (hn : 0 < n)
    (hv : Ne (asArith (S.prod b.f) n) 0) :
    (n : Real) <= R * X^r := by
  have xp : 0 < X := by linarith [h.hx]
  have rp : 0 < R := by linarith [h.hr]
  have np : 0 < (n : Real) := by exact_mod_cast hn
  have lp := prod_pos (s := S) (fun i _ => b.pos i)
  have u := Real.log_le_log np (b.range_prod S n (by simpa [asArith] using hv)).2
  rw [Real.log_mul (by positivity) lp.ne', Real.log_pow, b.log_sum h] at u
  apply (Real.log_le_log_iff np (by positivity : 0 < R * X ^ r)).mp
  rw [Real.log_mul rp.ne' (by positivity), Real.log_rpow xp]
  have hs' := mul_le_mul_of_nonneg_right hs (Real.log_pos h.hy).le
  have hn' : (S.card : Real) <= 20 := by
    exact_mod_cast (card_le_univ S).trans (by simpa using b.count)
  have hh := mul_le_mul_of_nonneg_left h.hi hr
  nlinarith [h.r, Real.log_two_lt_d9, (Nat.cast_nonneg S.card : 0 <= (S.card : Real))]

theorem lower (h : Large X R b.Y) (hs : 3/8 <= S.sum b.alpha)
    {n : Nat} (hn : 0 < n) (hv : Ne (asArith (S.prod b.f) n) 0) :
    X ^ (3/8 : Real) / R <= (n : Real) := by
  have xp : 0 < X := by linarith [h.hx]
  have rp : 0 < R := by linarith [h.hr]
  have np : 0 < (n : Real) := by exact_mod_cast hn
  have lp := prod_pos (s := S) (fun i _ => b.pos i)
  have u := Real.log_le_log lp (b.range_prod S n (by simpa [asArith] using hv)).1
  rw [b.log_sum h] at u
  apply (Real.log_le_log_iff (by positivity : 0 < X ^ (3/8 : Real) / R) np).mp
  rw [Real.log_div (by positivity) rp.ne', Real.log_rpow xp]
  linarith [h.lo, h.r, mul_le_mul_of_nonneg_right hs (Real.log_pos h.hy).le]

theorem not_mu (h : Large X R b.Y) {i : Fin m} (hi : 3/16 <= b.alpha i) :
    Ne (b.a i) Atom.mu := by
  intro he
  have xp : 0 < X := by linarith [h.hx]
  have hc := Real.log_le_log (b.pos i) (b.mu i he)
  rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) xp.ne'] at hc
  have hi' := b.log_sum h {i}
  rw [prod_singleton, sum_singleton] at hi'
  linarith [h.x, h.lo, mul_le_mul_of_nonneg_right hi (Real.log_pos h.hy).le,
    Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 3)]

end Teravainen.Identity.Blocks
