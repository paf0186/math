import PrimeOrders.Transfer
import PrimeOrders.Primes.FullSIGrid
import PrimeOrders.Primes.FullSIPowers

/- The short interval estimate with the sixth power of the logarithm. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

private theorem change_center {u v p m : Real} (h : |u-v| <= 1) :
    (m-v)^2 <= 4*(p-u)^2 + 4*(p-m)^2 + 2 := by
  have b : (u-v)^2 <= 1 := by
    simpa only [one_pow] using (sq_le_sq.mpr (h.trans_eq (abs_one.symm)))
  linarith only [b, sq_nonneg (2*p-u-m), sq_nonneg (m-2*u+v)]

private theorem theta_bound {q a X k : Nat} [NeZero q] {B h : Real}
    (hX : 8 <= X) (hL : 4 <= Real.log X) (hp : 1 <= k) (hx : k <= X)
    (close : |(k : Real) - h| <= 1)
    (bound : (starts X).sum (fun n =>
      (psiClass q a n k - (k : Real) / q.totient)^2) <= B * X * k * Real.log X ^ 6) :
    (starts X).sum (fun n => (theta q a n k - h / q.totient)^2) <=
      (4*B + 5130) * X * k * Real.log X ^ 6 := by
  have phi : (1 : Real) <= q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q))
  have cent : |(k : Real) / q.totient - h / q.totient| <= 1 := by
    rw [<- sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg q.totient : (0 : Real) <= q.totient)]
    exact (div_le_self (abs_nonneg _) phi).trans close
  have card : ((starts X).card : Real) <= 5*X := by
    exact_mod_cast (show (starts X).card <= 5*X by unfold starts; rw [Nat.card_Icc]; omega)
  have l : 1 <= Real.log X := by linarith
  have log46 : Real.log X ^ 4 <= Real.log X ^ 6 := by gcongr; norm_num
  have big : 1 <= (k : Real) * Real.log X ^ 6 := by
    have kp : (1 : Real) <= k := by exact_mod_cast hp
    calc
      _ = 1 * (1 : Real)^6 := by norm_num
      _ <= _ := by gcongr
  calc
    _ <= (starts X).sum (fun n =>
        4*(psiClass q a n k - (k : Real) / q.totient)^2 + 1026*k*Real.log X^6) := by
      apply sum_le_sum
      intro n hn
      refine (change_center (p := psiClass q a n k) cent).trans ?_
      have ub := (mem_Icc.mp hn).2
      have pow := full_power_correction q a (n := n) (X := X) (by omega) hp (by omega)
      linarith only [big, pow, mul_le_mul_of_nonneg_left log46 (Nat.cast_nonneg k)]
    _ <= 4*(B*X*k*Real.log X^6) + 5*X*(1026*k*Real.log X^6) := by
      rw [sum_add_distrib, <- mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left bound (by norm_num))
        (mul_le_mul_of_nonneg_right card (by positivity))
    _ = _ := by ring

/-- The character estimate is available up to length X. Allow the real
    length used in the main term to differ from the integer length by one. -/
private theorem discrete_bound (g : G) :
    Exists fun C : Real => 0 < C /\ Filter.Eventually (fun X : Nat =>
      forall q a : Nat, Dyadic q -> q <= X -> Nat.Coprime a q ->
        forall (k : Nat) (h : Real), 1 <= k -> k <= X -> |(k : Real)-h| <= 1 ->
        (starts X).sum (fun n => (theta q a n k - h / q.totient)^2) <=
          C * X * k * Real.log X ^ 6) atTop := by
  have ld := logDerivative g
  refine (perron g ld).elim fun A pe => (energy g ld).elim fun D en => ?_
  have dp := en.1
  have wp := waveCost_pos
  let B := 272 * waveCost * D + 40*A^2
  refine Exists.intro (4*B + 5130) (And.intro (by unfold B; positivity) ?_)
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [pe.2, en.2, eventually_ge_atTop 8, inf.eventually (eventually_ge_atTop 4)]
    with X err eb hX hL q a dy qx ha k h kp kx close
  have : NeZero q := by
    refine dy.elim fun i hi => ?_
    rw [hi]
    infer_instance
  have hL' : 4 <= Real.log X := hL
  refine theta_bound (B := B) hX hL' kp kx close (psiClass_mean_square ha (starts X) k ?_)
  intro chi
  have u := eb q dy qx chi ((X : Real)/k) (by positivity)
  exact character_estimate hX hL' dy chi kp kx (difference g) u.1 u.2 (err q dy qx chi)

private theorem two_lengths {x h : Real} (hx : 0 <= x) (hp : 1 <= h) :
    Nat.floor (x+h) - Nat.floor x = Nat.floor h \/
    Nat.floor (x+h) - Nat.floor x = Nat.floor h + 1 := by
  have low := Nat.floor_mono (add_le_add_right (Nat.floor_le (by linarith : 0 <= h)) x)
  have high := Nat.floor_mono (add_le_add_right (Nat.lt_floor_add_one h).le x)
  rw [Nat.floor_add_natCast hx] at low
  rw [<- add_assoc, Nat.floor_add_one (by positivity), Nat.floor_add_natCast hx] at high
  omega

/-- Uniform real lengths and scales in the full short interval estimate. -/
theorem full_si (g : G) : FullSI := by
  refine (discrete_bound g).elim fun C hc => ?_
  have cp := hc.1
  refine Exists.intro (512*C) (And.intro (by positivity) ?_)
  refine (eventually_atTop.1 hc.2).elim fun X0 start => ?_
  filter_upwards [eventually_ge_atTop 12, eventually_ge_atTop (X0 : Real)]
    with N hN big q a dy qN ha h hp hn
  let X := Nat.floor N + 1
  let H := Nat.floor h
  have lo : N <= (X : Real) := (Nat.lt_succ_floor N).le
  have hi : (X : Real) <= N + 1 := by
    unfold X
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by linarith)) _
  have hp' : 1 <= H := Nat.le_floor (by simpa using hp)
  have hn' : H+1 <= X := Nat.add_le_add_right (Nat.floor_mono hn) 1
  have a1 : (H : Real) <= h := Nat.floor_le (by linarith)
  have a2 : h < (H : Real)+1 := Nat.lt_floor_add_one h
  have b := start X (Nat.cast_le.mp (big.trans lo)) q a dy (Nat.cast_le.mp (qN.trans lo)) ha
  let f := fun k n : Nat => (theta q a n k - h / q.totient)^2
  have both (k : Nat) (kl : H <= k) (kh : k <= H+1) :
      (starts X).sum (f k) <= 256*C*N*h*Real.log N ^ 6 := by
    have c1 : (H : Real) <= k := by exact_mod_cast kl
    have c2 : (k : Real) <= H+1 := by exact_mod_cast kh
    have close : |(k : Real) - h| <= 1 := abs_le.mpr (by constructor <;> linarith)
    have x2 : (X : Real) <= 2*N := by linarith
    have k2 : (k : Real) <= 2*h := by linarith
    have xp : 0 < (X : Real) := by linarith
    have lp := Real.log_nonneg (by linarith : 1 <= (X : Real))
    have log2 : Real.log X <= 2 * Real.log N := by
      rw [show 2 * Real.log N = Real.log (N^2) by rw [Real.log_pow, Nat.cast_ofNat]]
      exact Real.log_le_log xp (by nlinarith)
    apply (b k h (hp'.trans kl) (kh.trans hn') close).trans
    calc
      _ <= C * (2*N) * (2*h) * (2*Real.log N)^6 := by gcongr
      _ = _ := by ring
  calc
    _ <= (starts X).sum (fun n => f H n + f (H+1) n) := by
      refine meanSq_le_starts hN lo hi _ (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
      intro x hx
      unfold thetaR
      rcases two_lengths hx hp with small | large
      . rw [small]
        exact le_add_of_nonneg_right (sq_nonneg _)
      . rw [large]
        exact le_add_of_nonneg_left (sq_nonneg _)
    _ <= 256*C*N*h*Real.log N ^ 6 + 256*C*N*h*Real.log N ^ 6 := by
      rw [sum_add_distrib]
      exact add_le_add (both H le_rfl (by omega)) (both (H+1) (by omega) le_rfl)
    _ = _ := by ring

end Young.PrimeOrders.Primes
