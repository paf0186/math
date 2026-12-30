import Eight.Reduction

/- Young 2612.10047, end of Section 11. Both passages to prefixes
are instances of the same recurrence. -/
namespace Young.Eight
open Filter Finset
open scoped Classical

noncomputable def oddFailures (s C y : Nat) : Finset Nat :=
  (Icc 1 y).filter fun m => Odd m /\ Not (Pass s C m)

noncomputable def oddBlock (s C x : Nat) : Finset Nat :=
  (Icc x (2*x)).filter fun m => Odd m /\ Not (Pass s C m)

def OddTests (s C : Nat) : Prop :=
  forall eta : Real, 0 < eta -> Filter.Eventually (fun x : Nat =>
    ((oddBlock s C x).card : Real) <= x * Real.log (Real.log x) ^ (-1 + eta)) atTop

namespace DyadicCount
noncomputable def ll (x : Nat) := Real.log (Real.log x)

def Rate (f : Nat -> Nat) : Prop :=
  forall eta : Real, 0 < eta -> Filter.Eventually (fun x : Nat =>
    (f x : Real) <= x * ll x ^ (-1+eta)) atTop

def Step (f g : Nat -> Nat) : Prop :=
  forall y : Nat, 6 <= y -> Exists fun z : Nat => Exists fun t : Nat =>
    y <= 3*z /\ 5*z <= 3*y /\ z <= t /\ t <= y /\ f y <= f z + g t

theorem unbounded : Tendsto ll atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem compare {z y : Nat} (big : 3 <= z) (large : 4 <= ll z)
    (lo : z <= y) (hi : y <= 3*z) : ll z <= ll y /\ ll y <= 5/4 * ll z := by
  have three : 3 <= (z : Real) := by exact_mod_cast big
  have zp : 0 < (z : Real) := by linarith
  have lz := Real.log_pos (by linarith : (1 : Real) < z)
  constructor
  . exact Real.log_le_log lz (Real.log_le_log zp (by exact_mod_cast lo))
  have upper : Real.log y <= 2 * Real.log z := by
    have le := Real.log_le_log (zp.trans_le (Nat.cast_le.mpr lo))
      (show (y : Real) <= 3*z by exact_mod_cast hi)
    rw [Real.log_mul (by norm_num) zp.ne'] at le
    linarith [Real.log_le_log (by norm_num : (0 : Real) < 3) three]
  have ly : 0 < Real.log y := lz.trans_le (Real.log_le_log zp (by exact_mod_cast lo))
  have h := Real.log_le_log ly upper
  rw [Real.log_mul (by norm_num) lz.ne'] at h
  unfold ll at *
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : Real) < 2)]

theorem weighted {x t : Real} (p : 0 < x) :
    x ^ (-1+t) * x = x ^ t := by
  rw [<- Real.rpow_add_one p.ne', show -1+t+1=t by ring]

theorem bound {f g : Nat -> Nat} (step : Step f g) (cap : forall y, f y <= y)
    (small : Rate g) {a : Real} (pos : 0 < a) :
    Exists fun K : Real => 5 <= K /\ Filter.Eventually (fun y : Nat =>
      (f y : Real) * ll y <= K * y * ll y ^ a) atTop := by
  have ready : Filter.Eventually (fun y : Nat =>
      6 <= y /\ 4 <= ll y /\ (g y : Real) <= y * ll y ^ (-1+a)) atTop :=
    (eventually_ge_atTop 6).and ((unbounded.eventually_ge_atTop 4).and (small a pos))
  cases eventually_atTop.mp ready with | intro N hN =>
  let K := 3*(N : Real)+6
  have K5 : 5 <= K := by unfold K; linarith [(show (0 : Real) <= N by positivity)]
  have K0 : 0 < K := by linarith
  refine Exists.intro K (And.intro K5 (eventually_atTop.mpr (Exists.intro N ?_)))
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro ny
    have h := hN y ny
    have py : 0 < ll y := by linarith [h.2.1]
    by_cases base : y <= 3*N
    . have yl : (y : Real) <= K := by
        unfold K
        exact_mod_cast (show y <= 3*N+6 by omega)
      have l : ll y <= K := (Real.log_le_self
        (Real.log_nonneg (show (1 : Real) <= y by exact_mod_cast (show 1 <= y by omega)))).trans
          ((Real.log_le_self (Nat.cast_nonneg _)).trans yl)
      calc
        _ <= (y : Real) * K := mul_le_mul (Nat.cast_le.mpr (cap y)) l py.le (by positivity)
        _ <= _ := by
          rw [mul_comm (y : Real)]
          exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith [h.2.1]) pos.le)
    cases step y h.1 with | intro z next =>
    cases next with | intro t data =>
    obtain dz := data.1
    obtain bz := data.2.1
    obtain zt := data.2.2.1
    obtain ty := data.2.2.2.1
    have nz : N <= z := by omega
    have hz := hN z nz
    have ht := hN t (by omega)
    have cz := compare (by omega) hz.2.1 (by omega : z <= y) dz
    have ct := compare (by omega) ht.2.1 ty (by omega)
    have lz : 0 < ll z := by linarith [hz.2.1]
    have lt : 0 < ll t := by linarith [ht.2.1]
    have iz := ih z (by omega) nz
    have it := mul_le_mul_of_nonneg_right ht.2.2 lt.le
    rw [mul_assoc, weighted lt] at it
    have first : (f z : Real) * ll y <= 5/4 * (K * z * ll y ^ a) := by
      calc
        _ <= f z * (5/4 * ll z) := mul_le_mul_of_nonneg_left cz.2 (by positivity)
        _ = 5/4 * (f z * ll z) := by ring
        _ <= _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact iz.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lz.le cz.1 pos.le) (by positivity))
    have second : (g t : Real) * ll y <= 5/4 * (y * ll y ^ a) := by
      calc
        _ <= g t * (5/4 * ll t) := mul_le_mul_of_nonneg_left ct.2 (by positivity)
        _ = 5/4 * (g t * ll t) := by ring
        _ <= _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact it.trans (mul_le_mul (by exact_mod_cast ty)
            (Real.rpow_le_rpow lt.le ct.1 pos.le) (by positivity) (by positivity))
    have sy : (5 : Real)*z <= 3*y := by exact_mod_cast bz
    have coef : 5/4*(K*z)+5/4*y <= K*y := by
      linarith [mul_le_mul_of_nonneg_left sy K0.le,
        mul_le_mul_of_nonneg_right K5 (show (0 : Real) <= y by positivity)]
    have total : (f y : Real) <= f z + (g t : Real) := by exact_mod_cast data.2.2.2.2
    linarith only [mul_le_mul_of_nonneg_right total py.le, first, second,
      mul_le_mul_of_nonneg_right coef (Real.rpow_nonneg py.le a)]

theorem transfer {f g : Nat -> Nat} (step : Step f g) (cap : forall y, f y <= y)
    (small : Rate g) : Rate f := by
  intro a pa
  have half : 0 < a/2 := by linarith
  cases bound step cap small half with | intro K h =>
  have lim : Tendsto (fun x => ll x ^ (a/2)) atTop atTop :=
    (tendsto_rpow_atTop half).comp unbounded
  filter_upwards [h.2, lim.eventually_ge_atTop K, unbounded.eventually_ge_atTop 1]
    with y b cost big
  have p : 0 < ll y := by linarith
  apply le_of_mul_le_mul_right _ p
  rw [mul_assoc (y : Real), weighted p]
  calc
    _ <= K*y*ll y^(a/2) := b
    _ <= ll y^(a/2)*y*ll y^(a/2) := by gcongr
    _ = y*ll y^a := by
      rw [mul_comm _ (y : Real), mul_assoc, <- Real.rpow_add p,
        show a/2+a/2=a by ring]

end DyadicCount

theorem Pass.twice {s C m : Nat} (ok : Pass s C m) : Pass s C (2*m) := by
  cases ok with | intro a ok =>
  cases ok with | intro n h =>
  exact Exists.intro (a+1) (Exists.intro n (And.intro
    (by rw [h.1, pow_succ', mul_assoc]) h.2))

theorem oddStep (s C : Nat) : DyadicCount.Step
    (fun y => (oddFailures s C y).card) (fun x => (oddBlock s C x).card) := by
  intro y big
  let z := (y+1)/2
  refine Exists.intro z (Exists.intro z (And.intro (by unfold z; omega)
    (And.intro (by unfold z; omega) (And.intro le_rfl (And.intro (by unfold z; omega) ?_)))))
  apply le_trans _ (card_union_le (oddFailures s C z) (oddBlock s C z))
  apply card_le_card
  intro m hm
  have h := mem_filter.mp hm
  have b := mem_Icc.mp h.1
  apply mem_union.mpr
  by_cases le : m <= z
  . exact Or.inl (mem_filter.mpr (And.intro (mem_Icc.mpr (And.intro b.1 le)) h.2))
  . exact Or.inr (mem_filter.mpr (And.intro (mem_Icc.mpr (by unfold z at *; omega)) h.2))

theorem allStep (s C : Nat) : DyadicCount.Step
    (fun y => (failures s C y).card) (fun y => (oddFailures s C y).card) := by
  intro y big
  refine Exists.intro (y/2) (Exists.intro y (And.intro (by omega)
    (And.intro (by omega) (And.intro (by omega) (And.intro le_rfl ?_)))))
  let even := (failures s C (y/2)).image (fun m => 2*m)
  apply le_trans _ ((card_union_le even (oddFailures s C y)).trans
    (Nat.add_le_add_right card_image_le _))
  apply card_le_card
  intro m hm
  have h := mem_filter.mp hm
  have b := mem_Icc.mp h.1
  apply mem_union.mpr
  cases Nat.even_or_odd' m with | intro n e =>
  rcases e with eq | eq
  . left
    apply mem_image.mpr
    exact Exists.intro n (And.intro (mem_filter.mpr (And.intro (mem_Icc.mpr (by omega))
      (fun ok => h.2 (by rw [eq]; exact ok.twice)))) eq.symm)
  . exact Or.inr (mem_filter.mpr (And.intro h.1 (And.intro (by rw [eq]; exact odd_two_mul_add_one _) h.2)))

theorem primeTests_of_odd {s C : Nat} (h : OddTests s C) : PrimeTests s C := by
  apply DyadicCount.transfer (allStep s C) (fun y => (card_filter_le _ _).trans (by simp))
  exact DyadicCount.transfer (oddStep s C) (fun y => (card_filter_le _ _).trans (by simp)) h

end Young.Eight
