/- Source: claude-review-four, Young/Review/FourLargeLS.lean.
   The added parameter tracks the large sieve constant. -/
import WithBV.Four.Sieve4
import WithBV.Four.SecondReduce

/-!
# (eq:four-large) from the arithmetic large sieve

For fixed `(L, v, L', v')` the `q` with a partner `q'` (`qL + v = q'L' + v'`)
lie in one class modulo `s = L'/g`. Writing `q = q0 + s y`, the four large
values `q, q', p, p'` are linear in `y` with slopes `s, L/g, sL, LL'/g` and
pairwise determinants dividing `D`, so `sieve4` applies.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- The `q` with a partner, all four large values prime. -/
noncomputable def Sq (Q : ℝ) (L v L' v' : ℕ) : Finset ℕ :=
  (Qs Q).filter fun q => ∃ q' ∈ Qs Q, q*L + v = q'*L' + v' ∧ q.Prime ∧ q'.Prime ∧
    (pv L v q).Prime ∧ (pv L' v' q').Prime

theorem Nq_le_Sq (Q B : ℝ) (L v L' v' : ℕ) (hL' : 0 < L') (B0 : 0 ≤ B)
    (hB : ∀ q ∈ Qs Q, ∀ q' ∈ Qs Q, lam q * lam q' * lam (pv L v q) * lam (pv L' v' q') ≤ B^4) :
    Nq Q L v L' v' ≤ B^4 * (Sq Q L v L' v').card := by
  unfold Nq
  have each : ∀ q ∈ Qs Q, ∑ q' ∈ Qs Q, (if q*L + v = q'*L' + v' then
      lam q * lam q' * lam (pv L v q) * lam (pv L' v' q') else 0) ≤
      B^4 * (if q ∈ Sq Q L v L' v' then 1 else 0) := by
    intro q hq
    rw [← sum_filter]
    have one : ((Qs Q).filter (fun q' => q*L + v = q'*L' + v')).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      have e1 := (mem_filter.mp ha).2; have e2 := (mem_filter.mp hb).2
      have : a * L' = b * L' := by omega
      exact Nat.eq_of_mul_eq_mul_right hL' this
    by_cases hS : q ∈ Sq Q L v L' v'
    · rw [if_pos hS, mul_one]
      calc _ ≤ ∑ q' ∈ (Qs Q).filter (fun q' => q*L + v = q'*L' + v'), B^4 :=
            sum_le_sum fun q' hq' => hB q hq q' (mem_filter.mp hq').1
        _ = ((Qs Q).filter (fun q' => q*L + v = q'*L' + v')).card * B^4 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * B^4 := mul_le_mul_of_nonneg_right (by exact_mod_cast one) (by positivity)
        _ = B^4 := one_mul _
    · rw [if_neg hS, mul_zero]
      refine le_of_eq (sum_eq_zero fun q' hq' => ?_)
      obtain ⟨hq'Q, he⟩ := mem_filter.mp hq'
      by_contra hne
      apply hS
      have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have h4 := right_ne_zero_of_mul hne
      exact mem_filter.mpr ⟨hq, q', hq'Q, he, prime_of_lam_ne h1, prime_of_lam_ne h2,
        prime_of_lam_ne h3, prime_of_lam_ne h4⟩
  calc _ ≤ ∑ q ∈ Qs Q, B^4 * (if q ∈ Sq Q L v L' v' then (1:ℝ) else 0) := sum_le_sum each
    _ = B^4 * (Sq Q L v L' v').card := by
        rw [← mul_sum, sum_boole]
        congr 2
        unfold Sq; rw [filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]

/-- Each factor of `D` divides `D`. -/
theorem fac_dvd (L v L' v' : ℕ) :
    (L:ℤ) ∣ Dz L v L' v' ∧ (L':ℤ) ∣ Dz L v L' v' ∧ ((v:ℤ) - v') ∣ Dz L v L' v' ∧
    ((v:ℤ) - (L - v + 1)) ∣ Dz L v L' v' ∧ ((v:ℤ) - (L' - v' + 1)) ∣ Dz L v L' v' ∧
    ((v':ℤ) - (L - v + 1)) ∣ Dz L v L' v' ∧ ((v':ℤ) - (L' - v' + 1)) ∣ Dz L v L' v' ∧
    (((L:ℤ) - v + 1) - (L' - v' + 1)) ∣ Dz L v L' v' := by
  unfold Dz
  set f1 := (v:ℤ) - v'
  set f2 := (v:ℤ) - (L - v + 1)
  set f3 := (v:ℤ) - (L' - v' + 1)
  set f4 := (v':ℤ) - (L - v + 1)
  set f5 := (v':ℤ) - (L' - v' + 1)
  set f6 := ((L:ℤ) - v + 1) - (L' - v' + 1)
  exact ⟨⟨L' * (f1*f2*f3*f4*f5*f6), by ring⟩, ⟨L * (f1*f2*f3*f4*f5*f6), by ring⟩,
    ⟨L * L' * (f2*f3*f4*f5*f6), by ring⟩, ⟨L * L' * (f1*f3*f4*f5*f6), by ring⟩,
    ⟨L * L' * (f1*f2*f4*f5*f6), by ring⟩, ⟨L * L' * (f1*f2*f3*f5*f6), by ring⟩,
    ⟨L * L' * (f1*f2*f3*f4*f6), by ring⟩, ⟨L * L' * (f1*f2*f3*f4*f5), by ring⟩⟩

section Det
variable {L v L' v' : ℕ} {q0 q0' s t g : ℤ}

/-- The four forms `q, q', p, p'` in `y`. -/
def fa (L v L' v' : ℕ) (q0 q0' : ℤ) : Fin 4 → ℤ :=
  ![q0, q0', q0 * L + (2*(v:ℤ) - L - 1), q0' * L' + (2*(v':ℤ) - L' - 1)]
def fb (L L' : ℕ) (s t : ℤ) : Fin 4 → ℤ := ![s, t, s * L, t * L']

theorem prime_dvd_of {l : ℕ} (hl : l.Prime) {x y : ℤ} (h : (l:ℤ) ∣ x * y) : (l:ℤ) ∣ x ∨ (l:ℤ) ∣ y :=
  (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd h

theorem dvd_D_of {l : ℕ} (hl : l.Prime) {D : ℤ} {x : ℤ} (hx : x ∣ D) (h : (l:ℤ) ∣ x) :
    l ∣ D.natAbs := by
  have := h.trans hx
  exact Int.natCast_dvd.mp this

theorem det_ok {l : ℕ} (hl : l.Prime) (hD : ¬ l ∣ (Dz L v L' v').natAbs)
    (R : q0 * L + v - v' = q0' * L') (hsg : s * g = L') (htg : t * g = L) :
    ∀ i j : Fin 4, i ≠ j → ¬ (l:ℤ) ∣ (fa L v L' v' q0 q0' i * fb L L' s t j -
      fa L v L' v' q0 q0' j * fb L L' s t i) := by
  obtain ⟨dL, dL', d1, d2, d3, d4, d5, d6⟩ := fac_dvd L v L' v'
  have bad : ∀ x : ℤ, x ∣ Dz L v L' v' → ¬ (l:ℤ) ∣ x := fun x hx h => hD (dvd_D_of hl hx h)
  have gs : ∀ d F : ℤ, g * d = F → ¬ (l:ℤ) ∣ F → ¬ (l:ℤ) ∣ d := fun d F e hF hd =>
    hF (e ▸ dvd_mul_of_dvd_right hd g)
  have two : ∀ x y : ℤ, x ∣ Dz L v L' v' → y ∣ Dz L v L' v' → ¬ (l:ℤ) ∣ x * y := by
    intro x y hx hy h
    rcases prime_dvd_of hl h with h | h
    · exact bad x hx h
    · exact bad y hy h
  have sL' : s ∣ Dz L v L' v' := (Dvd.intro g hsg).trans dL'
  have tL : t ∣ Dz L v L' v' := (Dvd.intro g htg).trans dL
  have neg : ∀ x : ℤ, ¬ (l:ℤ) ∣ x → ¬ (l:ℤ) ∣ -x := fun x h h' => h ((dvd_neg).mp h')
  -- the six determinants
  have e01 : g * (q0 * t - q0' * s) = -((v:ℤ) - v') := by linear_combination q0 * htg - q0' * hsg + R
  have n01 : ¬ (l:ℤ) ∣ (q0 * t - q0' * s) := gs _ _ e01 (neg _ (bad _ d1))
  have n02 : ¬ (l:ℤ) ∣ (q0 * (s * L) - (q0 * L + (2*(v:ℤ) - L - 1)) * s) := by
    have e : q0 * (s * L) - (q0 * L + (2*(v:ℤ) - L - 1)) * s = -(s * ((v:ℤ) - (L - v + 1))) := by
      ring
    rw [e]; exact neg _ (two _ _ sL' d2)
  have n03 : ¬ (l:ℤ) ∣ (q0 * (t * L') - (q0' * L' + (2*(v':ℤ) - L' - 1)) * s) := by
    have e : g * (q0 * (t * L') - (q0' * L' + (2*(v':ℤ) - L' - 1)) * s) =
        -((L':ℤ) * ((v:ℤ) - (L' - v' + 1))) := by
      linear_combination (q0 * L') * htg - (q0' * L' + (2*(v':ℤ) - L' - 1)) * hsg + L' * R
    exact gs _ _ e (neg _ (two _ _ dL' d3))
  have n12 : ¬ (l:ℤ) ∣ (q0' * (s * L) - (q0 * L + (2*(v:ℤ) - L - 1)) * t) := by
    have e : g * (q0' * (s * L) - (q0 * L + (2*(v:ℤ) - L - 1)) * t) =
        -((L:ℤ) * ((v':ℤ) - (L - v + 1))) := by
      linear_combination (q0' * L) * hsg - (q0 * L + (2*(v:ℤ) - L - 1)) * htg - L * R
    exact gs _ _ e (neg _ (two _ _ dL d4))
  have n13 : ¬ (l:ℤ) ∣ (q0' * (t * L') - (q0' * L' + (2*(v':ℤ) - L' - 1)) * t) := by
    have e : q0' * (t * L') - (q0' * L' + (2*(v':ℤ) - L' - 1)) * t =
        -(t * ((v':ℤ) - (L' - v' + 1))) := by ring
    rw [e]; exact neg _ (two _ _ tL d5)
  have n23 : ¬ (l:ℤ) ∣ ((q0 * L + (2*(v:ℤ) - L - 1)) * (t * L') -
      (q0' * L' + (2*(v':ℤ) - L' - 1)) * (s * L)) := by
    have e : g * ((q0 * L + (2*(v:ℤ) - L - 1)) * (t * L') -
        (q0' * L' + (2*(v':ℤ) - L' - 1)) * (s * L)) =
        -(((L:ℤ) * L') * (((L:ℤ) - v + 1) - (L' - v' + 1))) := by
      linear_combination ((q0 * L + (2*(v:ℤ) - L - 1)) * L') * htg -
        ((q0' * L' + (2*(v':ℤ) - L' - 1)) * L) * hsg + (L * L') * R
    have dLL : ((L:ℤ) * L') ∣ Dz L v L' v' := by unfold Dz; exact Dvd.intro _ rfl
    exact gs _ _ e (neg _ (two _ _ dLL d6))
  have sw : ∀ x y : ℤ, ¬ (l:ℤ) ∣ (x - y) → ¬ (l:ℤ) ∣ (y - x) := fun x y h h' =>
    h (by rw [show x - y = -(y - x) by ring]; exact (dvd_neg).mpr h')
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [fa, fb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hij ⊢ <;>
    first | exact absurd rfl hij | assumption | exact sw _ _ (by assumption)

end Det

/-- `p = qL + 2v - L - 1` as an integer. -/
theorem pv_int {L v q : ℕ} (hvL : v ≤ L) (hv : 1 ≤ v) (hq : 1 ≤ q) :
    ((pv L v q : ℕ) : ℤ) = q * L + (2*(v:ℤ) - L - 1) := by
  unfold pv
  have : L ≤ q * L := Nat.le_mul_of_pos_left L hq
  rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub hvL]
  push_cast; ring

/-- The four values at `y` are `q, q', p, p'`. -/
theorem vals_ok {L v L' v' : ℕ} {q0 q0' s t : ℤ} {q q' yy Z : ℕ} (hL : 1 ≤ L) (hL' : 1 ≤ L')
    (hvL : v ≤ L) (hv'L' : v' ≤ L') (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (qz : (q:ℤ) = q0 + s * yy) (hq' : (q':ℤ) = q0' + t * yy)
    (p1 : q.Prime) (p2 : q'.Prime) (p3 : (pv L v q).Prime) (p4 : (pv L' v' q').Prime)
    (Zq : Z ≤ q) (Zq' : Z ≤ q') :
    ∀ i, (fa L v L' v' q0 q0' i + fb L L' s t i * yy).natAbs.Prime ∧
      (Z:ℤ) ≤ fa L v L' v' q0 q0' i + fb L L' s t i * yy := by
  have q1 : 1 ≤ q := p1.one_lt.le
  have q'1 : 1 ≤ q' := p2.one_lt.le
  have pq := pv_int hvL hv q1
  have pq' := pv_int hv'L' hv' q'1
  have zq : (Z:ℤ) ≤ q := by exact_mod_cast Zq
  have zq' : (Z:ℤ) ≤ q' := by exact_mod_cast Zq'
  have q1z : (1:ℤ) ≤ q := by exact_mod_cast q1
  have q'1z : (1:ℤ) ≤ q' := by exact_mod_cast q'1
  have L1z : (1:ℤ) ≤ L := by exact_mod_cast hL
  have L'1z : (1:ℤ) ≤ L' := by exact_mod_cast hL'
  have v1z : (1:ℤ) ≤ v := by exact_mod_cast hv
  have v'1z : (1:ℤ) ≤ v' := by exact_mod_cast hv'
  have pge : (q:ℤ) ≤ (pv L v q : ℕ) := by
    rw [pq]
    have a : (0:ℤ) ≤ ((q:ℤ) - 1) * ((L:ℤ) - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have pge' : (q':ℤ) ≤ (pv L' v' q' : ℕ) := by
    rw [pq']
    have a : (0:ℤ) ≤ ((q':ℤ) - 1) * ((L':ℤ) - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  intro i
  fin_cases i
  · show (q0 + s * yy).natAbs.Prime ∧ (Z:ℤ) ≤ q0 + s * yy
    rw [← qz]; exact ⟨by simpa using p1, zq⟩
  · show (q0' + t * yy).natAbs.Prime ∧ (Z:ℤ) ≤ q0' + t * yy
    rw [← hq']; exact ⟨by simpa using p2, zq'⟩
  · show (q0 * L + (2*(v:ℤ) - L - 1) + s * L * yy).natAbs.Prime ∧
      (Z:ℤ) ≤ q0 * L + (2*(v:ℤ) - L - 1) + s * L * yy
    have e : q0 * L + (2*(v:ℤ) - L - 1) + s * L * yy = (pv L v q : ℕ) := by
      rw [pq, qz]; ring
    rw [e]; exact ⟨by simpa using p3, by linarith⟩
  · show (q0' * L' + (2*(v':ℤ) - L' - 1) + t * L' * yy).natAbs.Prime ∧
      (Z:ℤ) ≤ q0' * L' + (2*(v':ℤ) - L' - 1) + t * L' * yy
    have e : q0' * L' + (2*(v':ℤ) - L' - 1) + t * L' * yy = (pv L' v' q' : ℕ) := by
      rw [pq', hq']; ring
    rw [e]; exact ⟨by simpa using p4, by linarith⟩

theorem slopes_ok {L v L' v' : ℕ} {s t g : ℤ} (hsgz : s * g = L') (htgz : t * g = L) :
    ∀ l, l.Prime → ¬ l ∣ (Dz L v L' v').natAbs → ∀ i, ¬ (l:ℤ) ∣ fb L L' s t i := by
  obtain ⟨dL, dL', -⟩ := fac_dvd L v L' v'
  intro l hl hnd i hi
  have sL' : s ∣ Dz L v L' v' := (Dvd.intro g hsgz).trans dL'
  have tL : t ∣ Dz L v L' v' := (Dvd.intro g htgz).trans dL
  have bad : ∀ x : ℤ, x ∣ Dz L v L' v' → ¬ (l:ℤ) ∣ x := fun x hx h => hnd (dvd_D_of hl hx h)
  fin_cases i <;> simp only [fb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hi
  · exact bad _ sL' hi
  · exact bad _ tL hi
  · rcases prime_dvd_of hl hi with h | h
    · exact bad _ sL' h
    · exact bad _ dL h
  · rcases prime_dvd_of hl hi with h | h
    · exact bad _ tL h
    · exact bad _ dL' h

/-- The sieve bound for one quadruple. -/
theorem quad_bound_with {K : ℝ} (hK : 0 < K) (ls : LS.ArithLargeSieveWith K) (Q : ℝ) (hQ : 0 ≤ Q) (L v L' v' : ℕ)
    (hL : 1 ≤ L) (hL' : 1 ≤ L') (hvL : v < L) (hv'L' : v' < L') (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (Z Qv : ℕ) (hZ : 11 ≤ Z)
    (hZQ : Z ≤ Qv) (hZq : ∀ q ∈ Qs Q, Z ≤ q) (hD : Dz L v L' v' ≠ 0) :
    ((Sq Q L v L' v').card : ℝ) * ((exp (-1) * log Z * (8/35))^4 /
      Gf (Dz L v L' v').natAbs ^ 2 *
      (1 - (∑ l ∈ S4.SP Z (Dz L v L' v').natAbs, 4 * log l / l) / log Qv)) ≤
      K * (((⌊Q⌋₊ / (L' / Nat.gcd L L') + 1 : ℕ) : ℝ) + Qv^2) := by
  by_cases hne : (Sq Q L v L' v').Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul]; positivity
  set q0 := (Sq Q L v L' v').min' hne
  have hq0 : q0 ∈ Sq Q L v L' v' := min'_mem _ _
  obtain ⟨hq0Q, q0', hq0'Q, R0, -, -, -, -⟩ := mem_filter.mp hq0
  set g := Nat.gcd L L'
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ hL
  set s := L' / g
  set t := L / g
  have hsg : s * g = L' := Nat.div_mul_cancel (Nat.gcd_dvd_right L L')
  have htg : t * g = L := Nat.div_mul_cancel (Nat.gcd_dvd_left L L')
  have s0 : 0 < s := Nat.div_pos (Nat.le_of_dvd hL' (Nat.gcd_dvd_right L L')) g0
  have cop : Nat.Coprime s t := (Nat.coprime_div_gcd_div_gcd g0).symm
  have R : (q0:ℤ) * L + v - v' = q0' * L' := by
    have := congrArg (fun n : ℕ => (n:ℤ)) R0; push_cast at this; linarith
  -- every q in Sq is q0 + s y with partner q0' + t y
  have struct : ∀ q ∈ Sq Q L v L' v', q0 ≤ q ∧ s ∣ q - q0 ∧ ∃ q' ∈ Qs Q,
      q * L + v = q' * L' + v' ∧ q.Prime ∧ q'.Prime ∧ (pv L v q).Prime ∧ (pv L' v' q').Prime ∧
      (q':ℤ) = q0' + t * ((q - q0) / s : ℕ) := by
    intro q hq
    have le := min'_le _ _ hq
    obtain ⟨-, q', hq'Q, Rq, p1, p2, p3, p4⟩ := mem_filter.mp hq
    have Rqz : (q:ℤ) * L + v - v' = q' * L' := by
      have := congrArg (fun n : ℕ => (n:ℤ)) Rq; push_cast at this; linarith
    have key : ((q:ℤ) - q0) * t = ((q':ℤ) - q0') * s := by
      have e : (((q:ℤ) - q0) * t - ((q':ℤ) - q0') * s) * g = 0 := by
        have h1 : (t:ℤ) * g = L := by exact_mod_cast htg
        have h2 : (s:ℤ) * g = L' := by exact_mod_cast hsg
        linear_combination ((q:ℤ) - q0) * h1 - ((q':ℤ) - q0') * h2 + Rqz - R
      have := mul_eq_zero.mp e
      rcases this with h | h
      · linarith
      · exact absurd h (by exact_mod_cast g0.ne')
    have sd : (s:ℤ) ∣ ((q:ℤ) - q0) := by
      have : (s:ℤ) ∣ ((q:ℤ) - q0) * t := ⟨(q':ℤ) - q0', by rw [key]; ring⟩
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast cop)).dvd_of_dvd_mul_right this
    have sdn : s ∣ q - q0 := by
      have : ((q - q0 : ℕ) : ℤ) = (q:ℤ) - q0 := Nat.cast_sub le
      exact Int.natCast_dvd_natCast.mp (this ▸ sd)
    refine ⟨le, sdn, q', hq'Q, Rq, p1, p2, p3, p4, ?_⟩
    obtain ⟨y, hy⟩ := sdn
    rw [hy, Nat.mul_div_cancel_left _ s0]
    have hyz : (q:ℤ) - q0 = s * y := by
      have : ((q - q0 : ℕ) : ℤ) = (q:ℤ) - q0 := Nat.cast_sub le
      rw [← this, hy]; push_cast; ring
    have : ((q':ℤ) - q0') * s = (t * y) * s := by rw [← key, hyz]; ring
    have := mul_right_cancel₀ (by exact_mod_cast s0.ne' : (s:ℤ) ≠ 0) this
    linarith
  -- the y-map
  set φ : ℕ → ℕ := fun q => (q - q0) / s
  have inj : Set.InjOn φ (Sq Q L v L' v' : Set ℕ) := by
    intro a ha b hb he
    obtain ⟨la, sa, -⟩ := struct a ha
    obtain ⟨lb, sb, -⟩ := struct b hb
    simp only [φ] at he
    obtain ⟨ya, hya⟩ := sa; obtain ⟨yb, hyb⟩ := sb
    rw [hya, Nat.mul_div_cancel_left _ s0, hyb, Nat.mul_div_cancel_left _ s0] at he
    have : a - q0 = b - q0 := by rw [hya, hyb, he]
    omega
  set Sy := (Sq Q L v L' v').image φ
  have cardEq : Sy.card = (Sq Q L v L' v').card := card_image_of_injOn inj
  have hD' : (Dz L v L' v').natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hsgz : (s:ℤ) * g = L' := by exact_mod_cast hsg
  have htgz : (t:ℤ) * g = L := by exact_mod_cast htg
  have hb := slopes_ok (v := v) (v' := v') hsgz htgz
  have hdet := fun l (hl : l.Prime) (hnd : ¬ l ∣ (Dz L v L' v').natAbs) =>
    det_ok (L := L) (v := v) (L' := L') (v' := v') hl hnd R hsgz htgz
  have hS : ∀ y ∈ Sy, y < ⌊Q⌋₊ / s + 1 ∧ ∀ i, (fa L v L' v' q0 q0' i +
      fb L L' (s:ℤ) (t:ℤ) i * y).natAbs.Prime ∧ (Z:ℤ) ≤ fa L v L' v' q0 q0' i +
      fb L L' (s:ℤ) (t:ℤ) i * y := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    obtain ⟨le, sd, q', hq'Q, Rq, p1, p2, p3, p4, hq'⟩ := struct q hq
    have hqQ := (mem_filter.mp hq).1
    have qfl : q ≤ ⌊Q⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hqQ).1)
    obtain ⟨yy, hyy⟩ := sd
    have dq : (q - q0) / s = yy := by rw [hyy, Nat.mul_div_cancel_left _ s0]
    have φq : φ q = yy := dq
    have qz : (q:ℤ) = q0 + s * yy := by
      have : q = q0 + s * yy := by omega
      rw [this]; push_cast; ring
    rw [dq] at hq'
    rw [φq]
    have q1 : 1 ≤ q := p1.one_lt.le
    have q'1 : 1 ≤ q' := p2.one_lt.le
    have Zq := hZq q hqQ
    have Zq' := hZq q' hq'Q
    refine ⟨?_, vals_ok hL hL' hvL.le hv'L'.le hv hv' qz hq' p1 p2 p3 p4 Zq Zq'⟩
    have : yy ≤ ⌊Q⌋₊ / s := by
      rw [Nat.le_div_iff_mul_le s0]; rw [mul_comm]; omega
    omega
  have main := S4.sieve4_with hK ls (fa L v L' v' q0 q0') (fb L L' (s:ℤ) (t:ℤ)) (⌊Q⌋₊ / s + 1) Z Qv
    (Dz L v L' v').natAbs hZ hZQ hD' hb hdet Sy hS
  rw [cardEq] at main
  push_cast at main ⊢
  exact main

theorem quad_bound (ls : LS.ArithLargeSieve) (Q : ℝ) (hQ : 0 ≤ Q) (L v L' v' : ℕ)
    (hL : 1 ≤ L) (hL' : 1 ≤ L') (hvL : v < L) (hv'L' : v' < L') (hv : 1 ≤ v) (hv' : 1 ≤ v')
    (Z Qv : ℕ) (hZ : 11 ≤ Z)
    (hZQ : Z ≤ Qv) (hZq : ∀ q ∈ Qs Q, Z ≤ q) (hD : Dz L v L' v' ≠ 0) :
    ((Sq Q L v L' v').card : ℝ) * ((exp (-1) * log Z * (8/35))^4 /
      Gf (Dz L v L' v').natAbs ^ 2 *
      (1 - (∑ l ∈ S4.SP Z (Dz L v L' v').natAbs, 4 * log l / l) / log Qv)) ≤
      ((⌊Q⌋₊ / (L' / Nat.gcd L L') + 1 : ℕ) : ℝ) + Qv^2 := by
  simpa only [one_mul] using quad_bound_with one_pos (LS.with_one ls)
    Q hQ L v L' v' hL hL' hvL hv'L' hv hv' Z Qv hZ hZQ hZq hD

/-- `sum_{l in SP} 4 log l / l <= 8 log 4 (log Z / log 2 + 1)`. -/
theorem SP_logsum (Z D : ℕ) (hZ : 1 ≤ Z) :
    ∑ l ∈ S4.SP Z D, 4 * log l / l ≤ 8 * log 4 * (log Z / log 2 + 1) := by
  set K := Nat.log 2 Z + 1
  have hK : Z < 2^K := Nat.lt_pow_succ_log_self (by norm_num) Z
  have sub : S4.SP Z D ⊆ (Ioc 1 (2^K)).filter Nat.Prime := by
    intro l hl
    obtain ⟨h1, -⟩ := mem_filter.mp hl
    have pr := Nat.prime_of_mem_primesBelow h1
    have := Nat.lt_of_mem_primesBelow h1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.one_lt, by omega⟩, pr⟩
  have ls := LogSum.log_sum K
  have K' : (K:ℝ) ≤ log Z / log 2 + 1 := by
    have : (Nat.log 2 Z : ℝ) ≤ log Z / log 2 := by
      have h := Nat.pow_log_le_self 2 (by omega : Z ≠ 0)
      have : ((2:ℝ))^(Nat.log 2 Z) ≤ Z := by exact_mod_cast h
      have := log_le_log (by positivity) this
      rw [log_pow] at this
      rw [le_div_iff₀ (log_pos (by norm_num))]; linarith
    simp only [K]; push_cast; linarith
  calc _ = 4 * ∑ l ∈ S4.SP Z D, log (l:ℝ) / l := by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ ≤ 4 * ∑ p ∈ (Ioc 1 (2^K)).filter Nat.Prime, log (p:ℝ) / p := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg sub fun p hp _ => by
          have := (mem_filter.mp hp).2.one_lt
          have : (1:ℝ) < p := by exact_mod_cast this
          exact div_nonneg (log_nonneg this.le) (by linarith)
    _ ≤ 4 * (2 * log 4 * K) := mul_le_mul_of_nonneg_left ls (by norm_num)
    _ ≤ 8 * log 4 * (log Z / log 2 + 1) := by
        have : 0 ≤ log (4:ℝ) := log_nonneg (by norm_num)
        nlinarith

/-- Factors of `D` are nonzero for quadruples in the box off the discarded pairs. -/
theorem Dz_ne {Y : ℝ} (hY : 1 ≤ Y) {L v L' v' : ℕ} (hL : L ∈ Ls Y) (hv : v ∈ Vs Y)
    (hL' : L' ∈ Ls Y) (hv' : v' ∈ Vs Y) (hne : v ≠ v') (hu : (L:ℤ) - v ≠ (L':ℤ) - v') :
    Dz L v L' v' ≠ 0 := by
  obtain ⟨-, L1, L2, -⟩ := mem_filter.mp hL
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp hv
  obtain ⟨-, L1', L2', -⟩ := mem_filter.mp hL'
  obtain ⟨-, v1', v2', -⟩ := mem_filter.mp hv'
  have ne : ∀ x : ℤ, (0:ℝ) < x → x ≠ 0 := fun x h e => by rw [e] at h; simp at h
  unfold Dz
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_)
  · exact ne _ (by push_cast; linarith)
  · exact ne _ (by push_cast; linarith)
  · exact sub_ne_zero.mpr (by exact_mod_cast hne)
  · exact ne _ (by push_cast; linarith)
  · exact ne _ (by push_cast; linarith)
  · exact ne _ (by push_cast; linarith)
  · exact ne _ (by push_cast; linarith)
  · intro h; apply hu; linarith

/-- The numerical facts at scale `X` with `u = log X >= 2^30`. -/
theorem scale_facts {X : ℝ} (hX : exp (2^30) ≤ X) :
    let u := log X
    let Z := ⌊exp (u/200)⌋₊
    let Qv := ⌊exp (u/4)⌋₊
    11 ≤ Z ∧ Z ≤ Qv ∧ u / 400 ≤ log Z ∧ u / 5 ≤ log Qv ∧ log Z ≤ u / 200 ∧
      Yof X ≤ exp (u/8) ∧ 1 ≤ Yof X ∧ exp (u/200) ≤ X / Yof X / 10 ∧
      (Qv:ℝ)^2 ≤ exp (u/2) ∧ exp (u/2) ≤ X / Yof X ^ 2 ∧ log (4*X) ≤ 2*u ∧
      8 * log 4 * (log Z / log 2 + 1) / log Qv ≤ 1/2 := by
  intro u Z Qv
  have X0 : 0 < X := (exp_pos _).trans_le hX
  have hu : (2:ℝ)^30 ≤ u := by simpa using log_le_log (exp_pos _) hX
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have uX : exp u = X := exp_log X0
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have l4 : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; push_cast; ring
  -- exp lower bounds
  have big : ∀ a : ℝ, 0 < a → a * u ≥ 2^30 * a := fun a ha => by nlinarith
  have e1 : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ exp x := fun x _ => by linarith [add_one_le_exp x]
  have ez : (22:ℝ) ≤ exp (u/200) := by
    have := e1 (u/200) (by positivity); have : (2^30:ℝ)/200 ≤ u/200 := by linarith
    nlinarith
  have hZlo : exp (u/200) / 2 ≤ Z := by
    have := Nat.lt_floor_add_one (exp (u/200)); linarith
  have hZhi : (Z:ℝ) ≤ exp (u/200) := Nat.floor_le (exp_pos _).le
  have hQlo : exp (u/4) / 2 ≤ Qv := by
    have := Nat.lt_floor_add_one (exp (u/4))
    have : (2:ℝ) ≤ exp (u/4) := by have := e1 (u/4) (by positivity); nlinarith
    linarith
  have hQhi : (Qv:ℝ) ≤ exp (u/4) := Nat.floor_le (exp_pos _).le
  have Z11 : 11 ≤ Z := by
    have : (11:ℝ) ≤ Z := by linarith
    exact_mod_cast this
  have ZQ : Z ≤ Qv := Nat.floor_le_floor (exp_le_exp.mpr (by linarith))
  have Zpos : (0:ℝ) < Z := by linarith
  have logZlo : u / 400 ≤ log Z := by
    have := log_le_log (by positivity) hZlo
    rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at this
    have : log (2:ℝ) ≤ u/400 := by nlinarith
    linarith
  have logZhi : log (Z:ℝ) ≤ u / 200 := by
    have := log_le_log Zpos hZhi; rwa [log_exp] at this
  have logQlo : u / 5 ≤ log Qv := by
    have := log_le_log (by positivity) hQlo
    rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at this
    have : log (2:ℝ) ≤ u/20 := by nlinarith
    linarith
  -- Y bounds
  have Ysm : Yof X ≤ exp (u/8) := by
    unfold Yof; apply exp_le_exp.mpr
    have := rpow_div (t := u) 3 (by norm_num at hu ⊢; linarith)
    norm_num at this; linarith
  have Y1 : 1 ≤ Yof X := one_le_exp (rpow_nonneg u0.le _)
  have Y0 : 0 < Yof X := by linarith
  refine ⟨Z11, ZQ, logZlo, logQlo, logZhi, Ysm, Y1, ?_, ?_, ?_, ?_, ?_⟩
  · -- Q/10 >= exp(u/200)
    rw [div_div, le_div_iff₀ (by positivity)]
    calc exp (u/200) * (Yof X * 10) ≤ exp (u/200) * (exp (u/8) * exp (u/200 + u/8 + 3)) := by
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          apply mul_le_mul Ysm _ (by norm_num) (exp_pos _).le
          have : (10:ℝ) ≤ exp 3 := by
            have := pow_div_factorial_le_exp (x := (3:ℝ)) (by norm_num) 3
            norm_num [Nat.factorial] at this
            have := quadratic_le_exp_of_nonneg (x := (3:ℝ)) (by norm_num)
            have : exp (3:ℝ) = exp 1 * exp 2 := by rw [← exp_add]; norm_num
            have := Recip.exp_two_gt
            have := exp_one_gt_d9
            nlinarith
          exact this.trans (exp_le_exp.mpr (by linarith))
      _ = exp (u/200 + u/8 + (u/200 + u/8 + 3)) := by rw [← exp_add, ← exp_add]; ring_nf
      _ ≤ exp u := exp_le_exp.mpr (by linarith)
      _ = X := uX
  · calc (Qv:ℝ)^2 ≤ (exp (u/4))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQhi 2
      _ = exp (u/2) := by rw [← exp_nat_mul]; ring_nf
  · rw [le_div_iff₀ (by positivity)]
    calc exp (u/2) * Yof X ^ 2 ≤ exp (u/2) * (exp (u/8))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Y0.le Ysm 2) (exp_pos _).le
      _ = exp (u/2 + u/4) := by rw [← exp_nat_mul, ← exp_add]; ring_nf
      _ ≤ exp u := exp_le_exp.mpr (by linarith)
      _ = X := uX
  · rw [log_mul (by norm_num) X0.ne']
    have : log (4:ℝ) ≤ u := by linarith
    linarith
  · rw [div_le_iff₀ (by linarith)]
    have hx : log (Z:ℝ) / log 2 ≤ (u/200) / 0.69 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [log_nonneg (by linarith : (1:ℝ) ≤ Z)]
    have x0 : 0 ≤ log (Z:ℝ) / log 2 := div_nonneg (log_nonneg (by linarith)) (by linarith)
    have l4b : log (4:ℝ) ≤ 1.39 := by linarith
    have l40 : 0 ≤ log (4:ℝ) := by linarith
    have step : 8 * log 4 * (log (Z:ℝ) / log 2 + 1) ≤ 8 * 1.39 * ((u/200) / 0.69 + 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have : 8 * 1.39 * ((u/200) / 0.69 + 1) ≤ 1/2 * (u/5) := by
      have : (2:ℝ)^30 ≤ u := hu
      norm_num at this ⊢; nlinarith
    linarith

/-- (eq:four-large) from the arithmetic large sieve. -/
theorem fourLarge_with {K : ℝ} (hK : 0 < K) (ls : LS.ArithLargeSieveWith K) : FourLarge := by
  set c := (exp (-1) * (8/35))^4 with hc
  have c0 : 0 < c := by positivity
  refine ⟨K * 96 * 400^4 / c, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (exp (2^30))] with X big
  intro L hL v hv L' hL' v' hv' hne hu
  obtain ⟨Z11, ZQ, logZlo, logQlo, logZhi, Ysm, Y1, hZq0, Qv2, eu2, l4X, rhalf⟩ := scale_facts big
  set u := log X
  set Y := Yof X
  set Z := ⌊exp (u/200)⌋₊
  set Qv := ⌊exp (u/4)⌋₊
  have X0 : 0 < X := (exp_pos _).trans_le big
  have hu' : (2:ℝ)^30 ≤ u := by simpa using log_le_log (exp_pos _) big
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) hu'
  have Y0 : 0 < Y := by linarith
  obtain ⟨-, L1, L2, -⟩ := mem_filter.mp hL
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp hv
  obtain ⟨-, L1', L2', -⟩ := mem_filter.mp hL'
  obtain ⟨-, v1', v2', -⟩ := mem_filter.mp hv'
  have cast1 : ∀ n : ℕ, (1:ℝ) ≤ n → 1 ≤ n := fun n h => by exact_mod_cast h
  have hL1 : 1 ≤ L := cast1 L (by linarith)
  have hL1' : 1 ≤ L' := cast1 L' (by linarith)
  have hv1 : 1 ≤ v := cast1 v (by linarith)
  have hv1' : 1 ≤ v' := cast1 v' (by linarith)
  have hvL : v < L := by have : (v:ℝ) < L := by linarith
                         exact_mod_cast this
  have hvL' : v' < L' := by have : (v':ℝ) < L' := by linarith
                            exact_mod_cast this
  have hD := Dz_ne Y1 hL hv hL' hv' hne hu
  have hZq : ∀ q ∈ Qs (X / Y), Z ≤ q := by
    intro q hq
    have := (mem_filter.mp hq).2.1
    have hz : (Z:ℝ) ≤ q := (Nat.floor_le (exp_pos _).le).trans (hZq0.trans this)
    exact_mod_cast hz
  have qb := quad_bound_with hK ls (X / Y) (by positivity) L v L' v' hL1 hL1' hvL hvL' hv1 hv1' Z Qv
    Z11 ZQ hZq hD
  -- the sieve factor
  set G2 := Gf (Dz L v L' v').natAbs ^ 2
  have G20 : 0 < G2 := by have := Gf_one_le (Dz L v L' v').natAbs; positivity
  set r := (∑ l ∈ S4.SP Z (Dz L v L' v').natAbs, 4 * log l / l) / log Qv
  have hr : r ≤ 1/2 := by
    have lq : 0 < log (Qv:ℝ) := by linarith
    have := SP_logsum Z (Dz L v L' v').natAbs (by omega)
    exact (div_le_div_of_nonneg_right this lq.le).trans rhalf
  have fac : c * (u/400)^4 / (2 * G2) ≤ (exp (-1) * log Z * (8/35))^4 / G2 * (1 - r) := by
    have h1 : c * (u/400)^4 ≤ (exp (-1) * log Z * (8/35))^4 := by
      rw [hc, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have : exp (-1) * (8/35) * (u/400) ≤ exp (-1) * (8/35) * log Z :=
        mul_le_mul_of_nonneg_left logZlo (by positivity)
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) G20]
    have A0 : 0 ≤ (exp (-1) * log Z * (8/35))^4 := by positivity
    calc c * (u/400)^4 * G2 ≤ (exp (-1) * log Z * (8/35))^4 * G2 :=
          mul_le_mul_of_nonneg_right h1 G20.le
      _ ≤ (exp (-1) * log Z * (8/35))^4 * (2 * (1 - r)) * G2 := by
          apply mul_le_mul_of_nonneg_right _ G20.le
          have : 1 ≤ 2 * (1 - r) := by linarith
          nlinarith
      _ = (exp (-1) * log Z * (8/35))^4 * (1 - r) * (2 * G2) := by ring
  -- the right side
  set g := Nat.gcd L L'
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hL1
  set W := X * g / Y^2
  have W1 : exp (u/2) ≤ W := by
    have : X / Y^2 ≤ W := by
      unfold W
      have : (1:ℝ) / Y^2 ≤ g / Y^2 := div_le_div_of_nonneg_right g1 (by positivity)
      calc X / Y^2 = X * (1 / Y^2) := by ring
        _ ≤ X * (g / Y^2) := mul_le_mul_of_nonneg_left this X0.le
        _ = X * g / Y^2 := by ring
    linarith
  have rhs : (((⌊X / Y⌋₊ / (L' / g) + 1 : ℕ) : ℝ) + Qv^2) ≤ 3 * W := by
    have gd : g ∣ L' := Nat.gcd_dvd_right L L'
    have s0 : (0:ℝ) < ((L' / g : ℕ) : ℝ) := by
      have : 0 < L' / g := Nat.div_pos (Nat.le_of_dvd hL1' gd) (Nat.gcd_pos_of_pos_left _ hL1)
      exact_mod_cast this
    have sv : ((L' / g : ℕ) : ℝ) = L' / g := Nat.cast_div gd (by positivity)
    have m1 : ((⌊X / Y⌋₊ / (L' / g) : ℕ) : ℝ) ≤ X / Y / ((L' / g : ℕ) : ℝ) :=
      (Nat.cast_div_le).trans (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) s0.le)
    have m2 : X / Y / ((L' / g : ℕ) : ℝ) ≤ W := by
      rw [sv]
      have : X / Y / ((L':ℝ) / g) = X * g / (Y * L') := by field_simp
      rw [this]
      unfold W
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) Y0.le
    have eu : (1:ℝ) ≤ exp (u/2) := one_le_exp (by positivity)
    push_cast
    linarith
  have hcard : ((Sq (X / Y) L v L' v').card : ℝ) ≤ K * (3 * W) * (2 * G2) / (c * (u/400)^4) := by
    rw [le_div_iff₀ (by positivity)]
    have k := le_trans (mul_le_mul_of_nonneg_left fac (Nat.cast_nonneg _)) (qb.trans (mul_le_mul_of_nonneg_left rhs hK.le))
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at k
    linarith
  -- the weights
  have B0 : 0 ≤ log (4*X) := log_nonneg (by
    have : (1:ℝ) ≤ exp (2^30) := one_le_exp (by positivity)
    linarith)
  have hBb : ∀ q ∈ Qs (X / Y), ∀ q' ∈ Qs (X / Y),
      lam q * lam q' * lam (pv L v q) * lam (pv L' v' q') ≤ log (4*X)^4 := by
    intro q hq q' hq'
    have big' : exp 1024 ≤ X := le_trans (exp_le_exp.mpr (by norm_num)) big
    obtain ⟨-, -, -, a, b⟩ := box_lam big' hL hv hq
    obtain ⟨-, -, -, a', b'⟩ := box_lam big' hL' hv' hq'
    have l := lam_nonneg
    calc lam q * lam q' * lam (pv L v q) * lam (pv L' v' q')
        ≤ log (4*X) * log (4*X) * log (4*X) * log (4*X) := by
          gcongr <;> first | exact l _ | assumption
      _ = log (4*X)^4 := by ring
  have nq := Nq_le_Sq (X / Y) (log (4*X)) L v L' v' (by omega) B0 hBb
  have B4 : log (4*X)^4 ≤ (2*u)^4 := pow_le_pow_left₀ B0 l4X 4
  calc Nq (X / Y) L v L' v' ≤ log (4*X)^4 * (Sq (X / Y) L v L' v').card := nq
    _ ≤ (2*u)^4 * (K * (3 * W) * (2 * G2) / (c * (u/400)^4)) :=
        mul_le_mul B4 hcard (Nat.cast_nonneg _) (by positivity)
    _ = K * 96 * 400^4 / c * X * g / Y^2 * G2 := by
        unfold W; field_simp; ring

theorem fourLarge (ls : LS.ArithLargeSieve) : FourLarge :=
  fourLarge_with one_pos (LS.with_one ls)

end Young.Review
