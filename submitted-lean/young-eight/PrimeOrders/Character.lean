import PrimeOrders.Average

open MeasureTheory Finset Filter
noncomputable section
namespace Young.PrimeOrders

def mass (X : Nat) (f : Nat -> Complex) : Real :=
  (starts X).sum (fun n => Norm.norm (f n)^2)

theorem mass_sub {X : Nat} {f g : Nat -> Complex} {B C : Real}
    (bf : mass X f <= B) (bg : mass X g <= C) :
    mass X (fun n => f n - g n) <= 2*(B+C) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add bf bg) (by norm_num : (0 : Real) <= 2))
  unfold mass
  rw [<- sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro n _
  have h : Norm.norm (f n - g n)^2 <= (Norm.norm (f n) + Norm.norm (g n))^2 := by
    have := norm_sub_le (f n) (g n)
    gcongr
  apply h.trans
  nlinarith only [sq_nonneg (Norm.norm (f n) - Norm.norm (g n))]

theorem mass_add {X : Nat} {f g : Nat -> Complex} {B C : Real}
    (bf : mass X f <= B) (bg : mass X g <= C) :
    mass X (fun n => f n + g n) <= 2*(B+C) := by
  have ng : mass X (fun n => -g n) <= C := by simpa [mass] using bg
  simpa only [sub_neg_eq_add] using mass_sub bf ng

theorem kernel_mass {X h : Nat} {f : Real -> Complex} {C : Real}
    (hX : 8 <= X) (hL : 4 <= Real.log X) (hp : 0 < h) (hx : h <= X)
    (hf : Continuous f)
    (energy : integral (band X) (fun t => Norm.norm (f t)^2)
      <= C * Real.log X ^ 6 / ((X : Real)/h)) :
    mass X (fun n => wave X f (n+(h : Real)) - wave X f n + avgTerm X h n f) <=
      136 * waveCost * C * X * h * Real.log X ^ 6 := by
  let B := waveCost * C * X * h * Real.log X ^ 6
  have xp : 0 < X := by omega
  have pp := waveCost_pos
  have mw (v : Real) (v0 : 0 <= v) (vh : v <= h) :
      mass X (fun n => wave X f (n+v)) <= B := by
    apply (wave_mean hX v0 (vh.trans (Nat.cast_le.mpr hx)) hf).trans
    apply le_trans (mul_le_mul_of_nonneg_left energy (by positivity))
    exact le_of_eq (by unfold B; field_simp)
  have m0 : mass X (fun n => wave X f n) <= B := by
    simpa only [add_zero] using mw 0 le_rfl (by positivity)
  have endpts := mass_sub (mw h (by positivity) le_rfl) m0
  have avg : mass X (fun n => avgTerm X h n f) <= 64*B := avg_bound hX hL hp hf mw
  apply (mass_add endpts avg).trans
  exact le_of_eq (by unfold B; ring)

variable {q : Nat} [NeZero q]

def remainder (X : Nat) (chi : DirichletCharacter Complex q) (y : Nat) :=
  psi chi y - main chi y - vertical X chi y

theorem err_mass {X h : Nat} (chi : DirichletCharacter Complex q) {A : Real}
    (hX : 8 <= X) (hp : 0 < h) (hx : h <= X)
    (err : forall y : Nat, X/4 <= y -> y <= 5*X ->
      Norm.norm (remainder X chi y) <= A * Real.log X ^ 3) :
    mass X (fun n => remainder X chi (n+h) - remainder X chi n) <=
      20 * A^2 * X * h * Real.log X ^ 6 := by
  have card : ((starts X).card : Real) <= 5*X := by
    have c : (starts X).card <= 5*X := by unfold starts; rw [Nat.card_Icc]; omega
    exact_mod_cast c
  have shifted (v : Nat) (hv : v <= h) :
      mass X (fun n => remainder X chi (n+v)) <= 5*X*(A * Real.log X ^ 3)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right card (sq_nonneg (A * Real.log X ^ 3)))
    unfold mass
    rw [<- nsmul_eq_mul, <- sum_const]
    apply sum_le_sum
    intro n hn
    have b := mem_Icc.mp hn
    have := err (n+v) (by omega) (by omega)
    gcongr
  apply (mass_sub (shifted h le_rfl) (shifted 0 (by omega))).trans
  have hh : (1 : Real) <= h := by exact_mod_cast hp
  calc
    _ = 20 * A^2 * X * 1 * Real.log X ^ 6 := by ring
    _ <= _ := by gcongr

theorem character_estimate {X h : Nat} (hX : 8 <= X) (hL : 4 <= Real.log X)
    (dy : Dyadic q) (chi : DirichletCharacter Complex q) (hp : 0 < h) (hx : h <= X)
    {A C : Real} (diff : Difference)
    (hc : Continuous (weight X ((X : Real)/h) chi))
    (en : integral (band X) (fun t => Norm.norm (weight X ((X : Real)/h) chi t)^2)
      <= C * Real.log X ^ 6 / ((X : Real)/h))
    (err : forall y : Nat, X/4 <= y -> y <= 5*X ->
      Norm.norm (remainder X chi y) <= A * Real.log X ^ 3) :
    mass X (fun n => psi chi (n+h) - psi chi n - main chi h) <=
      (272 * waveCost * C + 40*A^2) * X * h * Real.log X ^ 6 := by
  let U := (X : Real)/h
  let f := weight X U chi
  have up : 0 < U := by unfold U; positivity
  have mk := kernel_mass hX hL hp hx hc en
  have me := err_mass chi hX hp hx err
  apply le_trans _ ((mass_add mk me).trans (le_of_eq (by ring)))
  unfold mass
  apply le_of_eq
  apply sum_congr rfl
  intro n hn
  have eq := diff X hL q dy chi U up n h (start_bounds hX hn).1 hp
  have e : vertical X chi (n+h) - vertical X chi n =
      wave X f (n+(h : Real)) - wave X f n + avgTerm X h n f := eq
  have lin : main chi (n+h) = main chi n + main chi h := by
    unfold main
    split <;> simp
  change _ = Norm.norm (wave X f (n+(h : Real)) - wave X f n + avgTerm X h n f +
    (remainder X chi (n+h) - remainder X chi n))^2
  rw [<- e, remainder, remainder, lin]
  congr 2
  ring

theorem character_si (pe : Perron) (en : Energy) (diff : Difference) : CharacterSI := by
  refine pe.elim fun A a => en.elim fun C c => ?_
  have cp := c.1
  have wp := waveCost_pos
  refine Exists.intro (272 * waveCost * C + 40*A^2) (And.intro (by positivity) ?_)
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  filter_upwards [a.2, c.2, eventually_ge_atTop 8, inf.eventually (eventually_ge_atTop 4)]
    with X err energy hX hL q inst dy qx chi h hp size
  have hx : h <= X := by nlinarith
  have u := energy q dy qx chi ((X : Real)/h) (by positivity)
  have hL' : 4 <= Real.log X := hL
  apply (character_estimate hX hL' dy chi hp hx diff u.1 u.2 (err q dy qx chi)).trans
  have one : 1 <= Real.log X := by linarith
  gcongr
  norm_num

end Young.PrimeOrders
