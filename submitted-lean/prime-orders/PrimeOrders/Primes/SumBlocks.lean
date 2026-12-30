import PrimeOrders.Primes.Counting
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/- Cumulative counts and reciprocal sums for the primes paper. The block hypothesis
   holds for every positive valuation, so we can sum the reciprocal
   weights directly over valuations and dyadic cofactor blocks. -/
open Filter Finset Real
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
namespace SumBlocks

/- A cofactor block maps injectively to its set of primes. -/

def level (F : Nat -> Prop) (x : Real) (j : Nat) :=
  (oddPrimes x).filter fun p => Exact j p /\ F p

theorem level_card (F : Nat -> Prop) (x : Real) (j : Nat) :
    ((level F x j).card : Real) = countAt F x j := by
  unfold level countAt countAll
  congr 3

def points (F : Nat -> Prop) (X j : Nat) :=
  ((sample X j).filter fun m => F (2^j*m+1)).image fun m => 2^j*m+1

theorem points_card (F : Nat -> Prop) (X j : Nat) :
    ((points F X j).card : Real) = blockCount F X j := by
  unfold points blockCount
  rw [card_image_of_injective]
  intro a b eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) (Nat.add_right_cancel eq)

theorem points_mem {F : Nat -> Prop} {X j m : Nat}
    (lo : X <= m) (hi : m < 2*X) (odd : Odd m)
    (pr : Nat.Prime (2^j*m+1)) (ok : F (2^j*m+1)) :
    Membership.mem (points F X j) (2^j*m+1) :=
  mem_image.mpr (Exists.intro m (And.intro (mem_filter.mpr
    (And.intro (mem_filter.mpr (And.intro (mem_Ico.mpr (And.intro lo hi))
      (And.intro odd pr))) ok)) rfl))

theorem trivial_block (F : Nat -> Prop) (X j : Nat) : blockCount F X j <= X := by
  apply Nat.cast_le.mpr
  apply le_trans (card_filter_le _ _)
  unfold sample
  apply le_trans (card_filter_le _ _)
  rw [Nat.card_Ico]
  omega

theorem split_prime {p : Nat} (pr : p.Prime) (odd : Odd p) :
    Exists fun j : Nat => 1 <= j /\ j <= p /\ Exact j p := by
  have h := pr.two_le
  refine (Nat.exists_eq_two_pow_mul_odd (show Ne (p-1) 0 by omega)).elim fun j hj =>
    hj.elim fun m hm => ?_
  have om := hm.1
  have eq := hm.2
  have one : 1 <= j := by
    by_contra! hz
    rw [show j = 0 by omega, pow_zero, one_mul] at eq
    rw [Nat.odd_iff] at om odd
    omega
  have bound := Nat.le_mul_of_pos_right (2^j) om.pos
  have := Nat.lt_two_pow_self (n := j)
  exact Exists.intro j (And.intro one (And.intro (by omega)
    (Exists.intro m (And.intro om (by omega)))))

theorem dyadic_index {m : Nat} (hm : 0 < m) :
    Exists fun k : Nat => k <= m /\ 2^k <= m /\ m < 2*2^k := by
  let k := Nat.log 2 m
  have lo : 2^k <= m := Nat.pow_log_le_self 2 hm.ne'
  refine Exists.intro k (And.intro (Nat.lt_two_pow_self.le.trans lo) (And.intro lo ?_))
  rw [<- pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) m

theorem cofactor_le {m j : Nat} {x : Real} (h : ((2^j*m+1 : Nat) : Real) <= x) :
    (m : Real) <= x / 2^j := by
  push_cast at h
  field_simp
  linarith

/-- A finite cover gives an upper bound even when its members overlap. -/
theorem sum_cover (s t : Finset Nat) (a : Nat -> Finset Nat)
    (w : Nat -> Real) (hw : forall p, 0 <= w p)
    (sub : forall p, Membership.mem s p ->
      Exists fun i => Membership.mem t i /\ Membership.mem (a i) p) :
    s.sum w <= t.sum fun i => (a i).sum w := by
  let f : (Sigma fun _ : Nat => Nat) -> Nat := fun z => z.2
  have inc : forall p, Membership.mem s p ->
      Membership.mem ((t.sigma a).image f) p := by
    intro p hp
    refine (sub p hp).elim fun i hi => ?_
    exact mem_image.mpr (Exists.intro (Sigma.mk i p) (And.intro (mem_sigma.mpr hi) rfl))
  apply (sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => hw p)).trans
  rw [sum_sigma' (f := fun _ p => w p)]
  exact sum_image_le_of_nonneg (g := f) (fun p _ => hw p)

def box (j : Nat) (y : Real) :=
  (Icc 1 (Nat.floor y)).image fun n => 2^j*n+1

theorem box_card (j : Nat) {y : Real} (hy : 0 <= y) :
    ((box j y).card : Real) <= y := by
  apply le_trans _ (Nat.floor_le hy)
  apply Nat.cast_le.mpr
  apply card_image_le.trans
  simp

theorem cover_card (s t : Finset Nat) (a : Nat -> Finset Nat)
    (j : Nat) {y : Real} (hy : 0 <= y)
    (sub : forall p, Membership.mem s p ->
      Or (Membership.mem (box j y) p)
        (Exists fun i => Membership.mem t i /\ Membership.mem (a i) p)) :
    (s.card : Real) <= y + t.sum fun i => ((a i).card : Real) := by
  have bound : s.card <= (box j y).card + t.sum (fun i => (a i).card) := by
    apply le_trans _ (Nat.add_le_add_left card_biUnion_le _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro p hp
    exact mem_union.mpr ((sub p hp).imp_right mem_biUnion.mpr)
  apply le_trans _ (add_le_add_left (box_card j hy) _)
  exact_mod_cast bound

theorem powers_le (t : Finset Nat) {z : Real} (hz : 0 <= z)
    (bound : forall k, Membership.mem t k -> (2 : Real)^k <= z) :
    (t.sum fun k => (2 : Real)^k) <= 2*z := by
  rcases t.eq_empty_or_nonempty with h | h
  . rw [h, sum_empty]
    positivity
  let n := t.max' h
  have sub : forall k, Membership.mem t k -> Membership.mem (range (n+1)) k :=
    fun k hk => mem_range.mpr (Nat.lt_succ_of_le (le_max' t k hk))
  apply (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => by positivity)).trans
  have eq := geom_sum_mul_add (1 : Real) (n+1)
  rw [one_add_one_eq_two, mul_one, pow_succ'] at eq
  linarith [bound n (max'_mem t h)]

theorem halves_le (t : Finset Nat) : (t.sum fun j => 1/(2 : Real)^j) <= 2 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : Real) <= 1/2)
    (by norm_num)).sum_le_tsum t (fun j _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  norm_num [div_pow] at h
  simpa only [one_div] using h

/- Both rates divided by log x are decreasing for log x >= exp 1.
   They change by a factor of at most 16 from x to its fourth root. -/

def density (d : Mode) (x : Real) := rate d x / log x

def numerator (d : Mode) (x : Real) : Real :=
  match d with
  | .original => 1
  | .extended => log (log x)

def power (d : Mode) : Real :=
  match d with
  | .original => 1/40
  | .extended => 1/4

theorem power_range (d : Mode) : 0 <= power d /\ power d <= 1 := by
  cases d <;> norm_num [power]

theorem as_power (d : Mode) {x : Real} (hx : 0 < log x) :
    rate d x = (numerator d x / log x) ^ power d := by
  cases d with
  | original =>
    simp only [rate, numerator, power, neg_div, Real.rpow_neg hx.le, one_div,
      Real.inv_rpow hx.le]
  | extended => rfl

theorem num_ge (d : Mode) {x : Real} (hx : exp 1 <= log x) :
    1 <= numerator d x := by
  cases d with
  | original => exact le_rfl
  | extended => simpa [numerator] using log_le_log (exp_pos _) hx

theorem density_ge (d : Mode) {x : Real} (hx : exp 1 <= log x) :
    1 / log x ^ 2 <= density d x := by
  have h1 : 1 <= log x := (one_le_exp (by norm_num : (0 : Real) <= 1)).trans hx
  have lp : 0 < log x := by linarith
  have lo : 1 / log x <= rate d x := by
    rw [as_power d lp]
    have le : 1 / log x <= 1 := by field_simp; exact h1
    calc
      _ = (1 / log x) ^ (1 : Real) := (Real.rpow_one _).symm
      _ <= (1 / log x) ^ power d :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) le (power_range d).2
      _ <= _ := Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (num_ge d hx) lp.le) (power_range d).1
  rw [density, show 1 / log x ^ 2 = 1 / log x / log x by ring]
  exact div_le_div_of_nonneg_right lo lp.le

theorem density_pos (d : Mode) {x : Real} (hx : exp 1 <= log x) :
    0 < density d x := by
  have lp : 0 < log x := (exp_pos _).trans_le hx
  exact lt_of_lt_of_le (by positivity) (density_ge d hx)

theorem density_anti (d : Mode) {X x : Real}
    (large : exp 1 <= log X) (pos : 0 < X) (le : X <= x) :
    density d x <= density d X := by
  have logs := log_le_log pos le
  have lp := (exp_pos _).trans_le large
  have lp' := lp.trans_le logs
  have ord : rate d x <= rate d X := by
    cases d with
    | original => exact Real.rpow_le_rpow_of_nonpos lp logs (by norm_num : (-1/40 : Real) <= 0)
    | extended =>
      have ll := log_nonneg ((one_le_exp (by norm_num : (0 : Real) <= 1)).trans
        (large.trans logs))
      exact Real.rpow_le_rpow (div_nonneg ll lp'.le)
        (Real.log_div_self_antitoneOn large (large.trans logs) logs) (by norm_num)
  have rp : 0 <= rate d x := by
    rw [as_power d lp']
    exact Real.rpow_nonneg (div_nonneg (zero_le_one.trans (num_ge d (large.trans logs))) lp'.le) _
  unfold density
  gcongr
  exact rp.trans ord

theorem density_le (d : Mode) {X x : Real} (large : exp 1 <= log X)
    (pos : 0 < X) (le : X <= x) (scale : log x <= 4*log X) :
    density d X <= 16*density d x := by
  have logs := log_le_log pos le
  have lp := (exp_pos _).trans_le large
  have lp' := lp.trans_le logs
  have npos := zero_le_one.trans (num_ge d large)
  have npos' := zero_le_one.trans (num_ge d (large.trans logs))
  have mono : numerator d X <= numerator d x := by
    cases d with
    | original => exact le_rfl
    | extended => exact log_le_log lp logs
  have base : numerator d X / log X <= 4*(numerator d x / log x) := by
    apply (div_le_div_of_nonneg_right mono lp.le).trans
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left scale npos']
  have ord : rate d X <= 4*rate d x := by
    rw [as_power d lp, as_power d lp']
    apply (Real.rpow_le_rpow (div_nonneg npos lp.le) base (power_range d).1).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have four := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : Real) <= 4)
      (power_range d).2
    rw [Real.rpow_one] at four
    exact mul_le_mul_of_nonneg_right four (by positivity)
  have rp : 0 <= rate d x := by rw [as_power d lp']; positivity
  unfold density
  apply (div_le_div_of_nonneg_right ord lp.le).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left scale rp]

def quarter (x : Real) := x ^ (1/4 : Real)

theorem quarter_large : Tendsto quarter atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0 : Real) < 1/4)

theorem quarter_pos {x : Real} (hx : 0 < x) : 0 < quarter x :=
  Real.rpow_pos_of_pos hx _

theorem quarter_sq {x : Real} (hx : 0 < x) : quarter x * quarter x = Real.sqrt x := by
  rw [quarter, <- Real.rpow_add hx, Real.sqrt_eq_rpow]
  norm_num

theorem small_cost (d : Mode) {x : Real} (hx : 0 < x)
    (large : exp 1 <= log x) (saving : log x ^ 2 <= quarter x) :
    1 <= quarter x * density d x := by
  have lp := (exp_pos _).trans_le large
  calc
    _ = log x ^ 2 * (1 / log x ^ 2) := by field_simp
    _ <= _ := mul_le_mul saving (density_ge d large) (by positivity) (quarter_pos hx).le

/- Discard blocks below the fourth root of x at each valuation.
   All valuations with 2^j > sqrt x lie in a single progression. -/

theorem at_bound (F : Nat -> Prop) {x y B : Real}
    (xp : 0 < x) (yp : 0 < y) (bp : 0 <= B) (j : Nat)
    (blocks : forall k : Nat, y <= (2 : Real)^k -> (2 : Real)^k <= x/2^j ->
      blockCount F (2^k) j <= (2 : Real)^k * B) :
    countAt F x j <= 2*y + 2*(x/2^j)*B := by
  let z := x / 2^j
  let t := (range (Nat.floor x+1)).filter fun k => y <= (2 : Real)^k /\ (2 : Real)^k <= z
  have sub : forall p, Membership.mem (level F x j) p ->
      Or (Membership.mem (box j (2*y)) p)
        (Exists fun k => Membership.mem t k /\ Membership.mem (points F (2^k) j) p) := by
    intro p hp
    have h := mem_filter.mp hp
    have prim := mem_filter.mp (mem_filter.mp h.1).1
    have lim := (mem_Icc.mp prim.1).2
    have ok := h.2.2
    refine h.2.1.elim fun m hm => ?_
    have eq := hm.2
    subst p
    have mm : m <= Nat.floor x := (Nat.le_mul_of_pos_left m (Nat.two_pow_pos j)).trans
      (Nat.le_of_succ_le lim)
    refine (dyadic_index hm.1.pos).elim fun k hk => ?_
    have lo : (2 : Real)^k <= m := by exact_mod_cast hk.2.1
    by_cases small : (2 : Real)^k < y
    . have hi : (m : Real) < 2*(2 : Real)^k := by exact_mod_cast hk.2.2
      have bd : (m : Real) <= 2*y := by linarith
      exact Or.inl (mem_image.mpr (Exists.intro m (And.intro (mem_Icc.mpr
        (And.intro hm.1.pos (Nat.le_floor bd))) rfl)))
    have key : Membership.mem t k := mem_filter.mpr (And.intro
      (mem_range.mpr (Nat.lt_succ_of_le (hk.1.trans mm)))
      (And.intro (le_of_not_gt small) (lo.trans (cofactor_le
        ((Nat.cast_le.mpr lim).trans (Nat.floor_le xp.le))))))
    exact Or.inr (Exists.intro k (And.intro key
      (points_mem hk.2.1 hk.2.2 hm.1 prim.2 ok)))
  rw [<- level_card]
  apply (cover_card _ t (fun k => points F (2^k) j) j (by positivity) sub).trans
  apply add_le_add le_rfl
  calc
    _ <= t.sum fun k => (2 : Real)^k*B := by
      apply sum_le_sum
      intro k hk
      rw [points_card]
      have rangeK := (mem_filter.mp hk).2
      exact blocks k rangeK.1 rangeK.2
    _ <= _ := by
      rw [<- sum_mul]
      exact mul_le_mul_of_nonneg_right
        (powers_le t (by positivity) (fun k hk => (mem_filter.mp hk).2.2)) bp

theorem all_bound (F : Nat -> Prop) {x B : Real} (x1 : 1 <= x) (bp : 0 <= B)
    (levels : forall j : Nat, 1 <= j -> (2 : Real)^j <= sqrt x ->
      countAt F x j <= (x/2^j)*B) :
    countAll F x <= sqrt x + 2*x*B := by
  have xp : 0 < x := by linarith
  have sq1 : 1 <= sqrt x := by simpa using sqrt_le_sqrt x1
  refine (exists_nat_pow_near sq1 (by norm_num : (1 : Real) < 2)).elim fun J hJ => ?_
  let t := Icc 1 J
  let y := x / 2^(J+1)
  have yp : 0 <= y := by unfold y; positivity
  have small : y <= sqrt x := by
    unfold y
    field_simp
    nlinarith [Real.sq_sqrt xp.le, mul_le_mul_of_nonneg_left hJ.2.le (sqrt_nonneg x)]
  have sub : forall p, Membership.mem ((oddPrimes x).filter F) p ->
      Or (Membership.mem (box (J+1) y) p)
        (Exists fun j => Membership.mem t j /\ Membership.mem (level F x j) p) := by
    intro p hp
    have h := mem_filter.mp hp
    have odd := mem_filter.mp h.1
    have prim := mem_filter.mp odd.1
    refine (split_prime prim.2 odd.2).elim fun j hj => ?_
    by_cases low : j <= J
    . exact Or.inr (Exists.intro j (And.intro (mem_Icc.mpr (And.intro hj.1 low))
        (mem_filter.mpr (And.intro h.1 (And.intro hj.2.2 h.2)))))
    refine hj.2.2.elim fun m hm => ?_
    let n := 2^(j-(J+1))*m
    have np : 0 < n := Nat.mul_pos (Nat.two_pow_pos _) hm.1.pos
    have eq : p = 2^(J+1)*n+1 := by
      unfold n
      rw [<- mul_assoc, <- pow_add, Nat.add_sub_of_le (by omega : J+1 <= j)]
      exact hm.2
    have lim : (p : Real) <= x :=
      (Nat.cast_le.mpr (mem_Icc.mp prim.1).2).trans (Nat.floor_le xp.le)
    rw [eq] at lim
    exact Or.inl (mem_image.mpr (Exists.intro n (And.intro
      (mem_Icc.mpr (And.intro np (Nat.le_floor (cofactor_le lim)))) eq.symm)))
  apply (cover_card _ t (level F x) (J+1) yp sub).trans
  apply add_le_add small
  calc
    _ <= t.sum fun j => 1/(2 : Real)^j * (x*B) := by
      apply sum_le_sum
      intro j hj
      have mem := mem_Icc.mp hj
      have pw : (2 : Real)^j <= 2^J := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) mem.2
      rw [level_card]
      apply (levels j mem.1 (pw.trans hJ.1)).trans
      exact le_of_eq (by ring)
    _ <= _ := by
      rw [<- sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (halves_le t) (by positivity)

theorem uniform_at (F : Nat -> Prop) (d : Mode) {C x : Real}
    (cp : 0 < C) (xp : 0 < x) (large : exp 1 <= log (quarter x))
    (lx : exp 1 <= log x) (saving : log x ^ 2 <= quarter x)
    (upper : forall X : Nat, quarter x <= X -> Dyadic X ->
      forall j : Nat, 1 <= j -> blockCount F X j <= C*X/log X * rate d X)
    (j : Nat) (one : 1 <= j) (cap : (2 : Real)^j <= sqrt x) :
    countAt F x j <= (x/2^j)*((2 + 32*C)*density d x) := by
  have q := quarter_pos xp
  have dp := density_pos d lx
  have low : sqrt x <= x/2^j := by
    field_simp
    nlinarith [Real.sq_sqrt xp.le, mul_le_mul_of_nonneg_left cap (sqrt_nonneg x)]
  have small : quarter x <= (x/2^j)*density d x := by
    calc
      _ <= quarter x*(quarter x*density d x) :=
        le_mul_of_one_le_right q.le (small_cost d xp lx saving)
      _ = sqrt x * density d x := by rw [<- mul_assoc, quarter_sq xp]
      _ <= _ := mul_le_mul_of_nonneg_right low dp.le
  apply (at_bound F xp q (show 0 <= 16*C*density d x by positivity) j ?_).trans
  . linarith only [small]
  intro k lo hi
  let X := (2 : Nat)^k
  have eq : (X : Real) = 2^k := by unfold X; push_cast; rfl
  have qx : quarter x <= X := by rwa [eq]
  have Xp := q.trans_le qx
  have Xx : (X : Real) <= x := by
    rw [eq]
    exact hi.trans (div_le_self xp.le (by exact_mod_cast (Nat.one_le_two_pow (n := j))))
  have big := large.trans (log_le_log q qx)
  have sc : log x <= 4*log X := by
    have l := log_le_log q qx
    rw [quarter, log_rpow xp] at l
    linarith
  apply (upper X qx (Exists.intro k rfl) j one).trans
  calc
    _ = C*X*density d X := by unfold density; ring
    _ <= C*X*(16*density d x) :=
      mul_le_mul_of_nonneg_left (density_le d big Xp Xx sc) (by positivity)
    _ = _ := by rw [eq]; ring

theorem global (F : Nat -> Prop) (d : Mode) (up : BlockUpper F (rate d)) :
    GlobalUpper F (rate d) := by
  refine up.elim fun C h => ?_
  have cp := h.1
  refine (eventually_atTop.mp h.2).elim fun N hN => ?_
  let A := 2 + 32*C
  have ap : 0 < A := by unfold A; positivity
  refine Exists.intro (1 + 2*A) (And.intro (by positivity) ?_)
  filter_upwards [eventually_ge_atTop 1, quarter_large.eventually (eventually_ge_atTop (N : Real)),
    (tendsto_log_atTop.comp quarter_large).eventually (eventually_ge_atTop (exp 1)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (exp 1)),
    PrimesReview.log_pow_le_rpow 2 1 (by norm_num : (0 : Real) < 1/4)] with x x1 big lq lx save
  have xp : 0 < x := by linarith
  rw [one_mul] at save
  have dp := density_pos d lx
  have part := uniform_at F d cp xp lq lx save
    (fun X hx => hN X (Nat.cast_le.mp (big.trans hx)))
  constructor
  . have small : sqrt x <= x*density d x := by
      have qle : quarter x <= sqrt x := by
        rw [quarter, sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
      calc
        _ <= sqrt x * (quarter x*density d x) :=
          le_mul_of_one_le_right (sqrt_nonneg _) (small_cost d xp lx save)
        _ <= sqrt x * (sqrt x*density d x) := by gcongr
        _ = _ := by rw [<- mul_assoc, Real.mul_self_sqrt xp.le]
    apply (all_bound F x1 (show 0 <= A*density d x by positivity) part).trans
    apply (add_le_add small le_rfl).trans
    exact le_of_eq (by unfold density; ring)
  . intro j one cap
    apply (part j one cap).trans
    calc
      _ = A*((x/2^j)*density d x) := by unfold A; ring
      _ <= (1+2*A)*((x/2^j)*density d x) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by unfold density; ring

/- For fixed j take the largest dyadic X with 2^(j+1)*X <= x.
   The whole block is counted and X > x/2^(j+2). -/

theorem full_block (F : Nat -> Prop) {X j : Nat} (one : 1 <= j)
    {x : Real} (fit : 2*(2 : Real)^j*X <= x) :
    blockCount F X j <= countAt F x j := by
  rw [<- points_card]
  rw [<- level_card]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  refine (mem_image.mp hp).elim fun m hm => ?_
  have eq := hm.2
  subst p
  have ok := mem_filter.mp hm.1
  have sm := mem_filter.mp ok.1
  have bound : 2^j*m+1 <= 2*2^j*X := by
    have hi := Nat.mul_lt_mul_of_pos_left (mem_Ico.mp sm.1).2 (Nat.two_pow_pos j)
    rw [show 2^j*(2*X) = 2*2^j*X by ring] at hi
    exact hi
  have lim : 2^j*m+1 <= Nat.floor x :=
    bound.trans (Nat.le_floor (by push_cast; exact fit))
  have odd : Odd (2^j*m+1) := by
    refine Exists.intro (2^(j-1)*m) ?_
    rw [<- mul_assoc, <- pow_succ', Nat.sub_add_cancel one]
  apply mem_filter.mpr
  refine And.intro ?_ (And.intro (Exists.intro m (And.intro sm.2.1 rfl)) ok.2)
  apply mem_filter.mpr
  exact And.intro (mem_filter.mpr (And.intro (mem_Icc.mpr (And.intro (by omega) lim))
    sm.2.2)) odd

theorem fixed (F : Nat -> Prop) (d : Mode) (j : Nat) (one : 1 <= j)
    (lo : BlockLower F (rate d) j) : FixedLower F (rate d) j := by
  refine lo.elim fun c h => ?_
  have cp := h.1
  refine (eventually_atTop.mp h.2).elim fun N hN => ?_
  let a := 2*(2 : Real)^j
  have ap : 0 < a := by unfold a; positivity
  have a1 : 1 <= a := by
    have p : (1 : Real) <= 2^j := by exact_mod_cast (Nat.one_le_two_pow (n := j))
    unfold a
    linarith
  refine Exists.intro (c/(2*a)) (And.intro (by positivity) ?_)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (2*a*N),
    eventually_ge_atTop (2*a*exp (exp 1))] with x xa xn xl
  have xp := ap.trans_le xa
  have z : 1 <= x/a := by field_simp; exact xa
  refine (exists_nat_pow_near z (by norm_num : (1 : Real) < 2)).elim fun k hk => ?_
  let X := (2 : Nat)^k
  have eq : (X : Real) = 2^k := by unfold X; push_cast; rfl
  have Xp : (0 : Real) < X := by rw [eq]; positivity
  have fit : a*X <= x := by
    have t := hk.1
    field_simp at t
    rw [eq]
    linarith
  have size : x <= 2*a*X := by
    have t := hk.2
    rw [pow_succ] at t
    field_simp at t
    rw [eq]
    linarith
  have nx : (N : Real) <= X := le_of_mul_le_mul_left (xn.trans size) (by positivity)
  have ex : exp (exp 1) <= X := le_of_mul_le_mul_left (xl.trans size) (by positivity)
  have big := (Real.le_log_iff_exp_le Xp).mpr ex
  have xx : (X : Real) <= x := (le_mul_of_one_le_left Xp.le a1).trans fit
  have dp := density_pos d (big.trans (log_le_log Xp xx))
  have cut : x/(2*a) <= X := by field_simp; linarith
  calc
    _ = c*(x/(2*a))*density d x := by unfold density; ring
    _ <= c*X*density d X :=
      mul_le_mul (mul_le_mul_of_nonneg_left cut cp.le) (density_anti d big Xp xx)
        dp.le (by positivity)
    _ = c*X/log X * rate d X := by unfold density; ring
    _ <= blockCount F X j := hN X (Nat.cast_le.mp nx) (Exists.intro k rfl)
    _ <= _ := full_block F one fit

/- For X = 2^k the reciprocal weight cancels X. Cauchy condensation
   in k leaves a series bounded by a constant times the sum of 1/n^2. -/

def term (k : Nat) : Real :=
  1 / (k * log 2) * exp (-2 * sqrt (log (k * log 2)))

theorem term_nonneg (k : Nat) : 0 <= term k := by
  have := log_pos (by norm_num : (1 : Real) < 2)
  unfold term
  positivity

theorem term_anti {m n : Nat} (hm : 0 < m) (le : m <= n) :
    term n <= term m := by
  have lp := log_pos (by norm_num : (1 : Real) < 2)
  have mp : 0 < (m : Real)*log 2 := by positivity
  have ord : (m : Real)*log 2 <= n*log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) lp.le
  unfold term
  apply mul_le_mul (one_div_le_one_div_of_le mp ord) _ (exp_pos _).le (by positivity)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt (log_le_log mp ord))
    (by norm_num))

theorem exp_bound {n t : Real} (hn : 0 < n) (ht : n <= 4*t) :
    exp (-2 * sqrt t) <= 24 / n^2 := by
  have tp : 0 <= t := by linarith
  have lower := Real.pow_div_factorial_le_exp (2*sqrt t) (show 0 <= 2*sqrt t by positivity) 4
  rw [show (2*sqrt t)^4 = 16*t^2 by
    rw [show (2*sqrt t)^4 = 16*((sqrt t)^2)^2 by ring, Real.sq_sqrt tp]] at lower
  norm_num [Nat.factorial] at lower
  rw [neg_mul, exp_neg]
  have ep := exp_pos (2*sqrt t)
  field_simp
  nlinarith [sq_le_sq' (show -(4*t) <= n by linarith) ht]

theorem term_summable : Summable term := by
  apply (summable_condensed_iff_of_nonneg term_nonneg (fun _ _ => term_anti)).mp
  have lp := log_pos (by norm_num : (1 : Real) < 2)
  apply Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : Nat))).mul_left (24/log 2))
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := Real)).eventually
    (eventually_ge_atTop (-4*log (log 2)))] with n hn big
  have np : 0 < (n : Real) := by exact_mod_cast hn
  have scale : (n : Real) <= 4*log ((2 : Real)^n*log 2) := by
    rw [log_mul (by positivity) lp.ne', log_pow]
    nlinarith [Real.log_two_gt_d9]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (term_nonneg _))]
  unfold term
  push_cast
  calc
    _ = (1 / log 2) * exp (-2 * sqrt (log ((2 : Real)^n*log 2))) := by field_simp
    _ <= (1 / log 2) * (24 / (n : Real)^2) :=
      mul_le_mul_of_nonneg_left (exp_bound np scale) (by positivity)
    _ = _ := by ring

/-- The finitely many initial blocks have trivial density at most one. -/
theorem majorant (F : Nat -> Prop) (up : BlockUpper F initialRate) :
    Exists fun b : Nat -> Real => Summable b /\ (forall k, 0 <= b k) /\
      forall k j : Nat, 1 <= j -> blockCount F (2^k) j <= (2 : Real)^k*b k := by
  refine up.elim fun C h => ?_
  refine (eventually_atTop.mp h.2).elim fun N hN => ?_
  let b (k : Nat) := if N <= 2^k then C * term k else 1
  refine Exists.intro b (And.intro ?_ (And.intro ?_ ?_))
  . refine (summable_congr_atTop ?_).mpr (term_summable.mul_left C)
    filter_upwards [eventually_ge_atTop N] with k hk
    exact ite_eq_left (hk.trans Nat.lt_two_pow_self.le)
  . intro k
    unfold b
    split
    . exact mul_nonneg h.1.le (term_nonneg k)
    . exact zero_le_one
  . intro k j one
    unfold b
    split
    next large =>
      apply (hN _ large (Exists.intro k rfl) j one).trans
      unfold initialRate term
      push_cast
      rw [log_pow]
      ring_nf
      exact le_rfl
    next =>
      rw [mul_one]
      exact_mod_cast trivial_block F (2^k) j

def recip (p : Nat) : Real := 1 / (p : Real)

theorem recip_nonneg (p : Nat) : 0 <= recip p := by unfold recip; positivity

theorem block_recip (F : Nat -> Prop) (k j : Nat) {B : Real}
    (bound : blockCount F (2^k) j <= (2 : Real)^k*B) :
    (points F (2^k) j).sum recip <= 1/(2 : Real)^j * B := by
  let c := 1 / ((2 : Real)^j*2^k)
  have cp : 0 < c := by unfold c; positivity
  calc
    _ <= (points F (2^k) j).sum (fun _ => c) := by
      apply sum_le_sum
      intro p hp
      refine (mem_image.mp hp).elim fun m hm => ?_
      have lo := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hm.1).1).1).1
      have le : 2^j*2^k <= p := by
        rw [<- hm.2]
        exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_succ _)
      exact one_div_le_one_div_of_le (by positivity : (0 : Real) < 2^j*2^k)
        (by exact_mod_cast le)
    _ = blockCount F (2^k) j * c := by rw [sum_const, nsmul_eq_mul, points_card]
    _ <= (2 : Real)^k*B*c := mul_le_mul_of_nonneg_right bound cp.le
    _ = _ := by unfold c; field_simp

/-- Sum over all the blocks needed for one valuation below a finite cutoff. -/
theorem level_recip (F : Nat -> Prop) (n j : Nat) (s : Finset Nat)
    (mem : forall p, Membership.mem s p -> p < n /\ p.Prime /\ Exact j p /\ F p)
    {b : Nat -> Real} (sb : Summable b) (bn : forall k, 0 <= b k)
    (bound : forall k : Nat, blockCount F (2^k) j <= (2 : Real)^k*b k) :
    s.sum recip <= 1/(2 : Real)^j * tsum b := by
  have sub : forall p, Membership.mem s p ->
      Exists fun k => Membership.mem (range n) k /\ Membership.mem (points F (2^k) j) p := by
    intro p hp
    have h := mem p hp
    refine h.2.2.1.elim fun m hm => ?_
    have eq := hm.2
    subst p
    have low := Nat.le_mul_of_pos_left m (Nat.two_pow_pos j)
    refine (dyadic_index hm.1.pos).elim fun k hk => ?_
    have lim := h.1
    exact Exists.intro k (And.intro (mem_range.mpr (by have := hk.1; omega))
      (points_mem hk.2.1 hk.2.2 hm.1 h.2.1 h.2.2.2))
  apply (sum_cover s (range n) (fun k => points F (2^k) j) recip recip_nonneg sub).trans
  calc
    _ <= (range n).sum fun k => 1/(2 : Real)^j*b k :=
      sum_le_sum fun k _ => block_recip F k j (bound k)
    _ <= _ := by
      rw [<- mul_sum]
      exact mul_le_mul_of_nonneg_left (sb.sum_le_tsum _ (fun k _ => bn k)) (by positivity)

theorem odd_recip (F : Nat -> Prop) (up : BlockUpper F initialRate) :
    Summable fun p : Nat => if p.Prime /\ Odd p /\ F p then recip p else 0 := by
  refine (majorant F up).elim fun b hb => ?_
  have sb := hb.1
  have bn := hb.2.1
  apply summable_of_sum_range_le (c := 2 * tsum b)
  . intro p
    split
    . exact recip_nonneg p
    . exact le_rfl
  intro n
  rw [<- sum_filter]
  let s := (range n).filter fun p => p.Prime /\ Odd p /\ F p
  let a (j : Nat) := s.filter (Exact j)
  have sub : forall p, Membership.mem s p ->
      Exists fun j => Membership.mem (Ico 1 n) j /\ Membership.mem (a j) p := by
    intro p hp
    have h := mem_filter.mp hp
    refine (split_prime h.2.1 h.2.2.1).elim fun j hj => ?_
    exact Exists.intro j (And.intro (mem_Ico.mpr (And.intro hj.1
      (hj.2.1.trans_lt (mem_range.mp h.1)))) (mem_filter.mpr (And.intro hp hj.2.2)))
  apply (sum_cover s (Ico 1 n) a recip recip_nonneg sub).trans
  calc
    _ <= (Ico 1 n).sum fun j => 1/(2 : Real)^j * tsum b := by
      apply sum_le_sum
      intro j hj
      apply level_recip F n j _ _ sb bn (fun k => hb.2.2 k j (mem_Ico.mp hj).1)
      intro p hp
      have m := mem_filter.mp hp
      have h := mem_filter.mp m.1
      exact And.intro (mem_range.mp h.1) (And.intro h.2.1 (And.intro m.2 h.2.2.2))
    _ <= _ := by
      rw [<- sum_mul]
      exact mul_le_mul_of_nonneg_right (halves_le _) (tsum_nonneg bn)

end SumBlocks

theorem sum_blocks : SumBlocks :=
  fun F d => And.intro (SumBlocks.global F d) (SumBlocks.fixed F d)

theorem summable_misses : SummableMisses := by
  intro F up
  refine (summable_congr_atTop ?_).mpr (SumBlocks.odd_recip F up)
  filter_upwards [eventually_gt_atTop 2] with p hp
  by_cases pr : p.Prime
  . simp [pr, pr.odd_of_ne_two hp.ne', SumBlocks.recip]
  . simp [pr]

end Young.PrimeOrders.Primes
