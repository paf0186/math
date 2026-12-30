/- Source: claude-young-review, Review/Lemma1/Gowers.lean. -/
import Mathlib

/-!
# Gowers sums on a finite abelian group and the box inequality

`gS m F` is `||F||_{U^m}^{2^m}`, defined recursively by
`gS 0 F = E F` and `gS (m+1) F = E_h gS m (F conj F(. + h))`.
`box` is LEMMA1.md Lemma 3.5: for `g_i` of modulus at most one with `g_i`
independent of `t_i`, `|E_t F(t_1 + ... + t_m) prod g_i(t)|^(2^m) <= gS m F`.
-/

open Finset ComplexConjugate

namespace Review.Lemma1

/-- Average of a complex function over a finite type. -/
noncomputable def avg {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  (Fintype.card α : ℂ)⁻¹ * ∑ x, f x

/-- Average of a real function over a finite type. -/
noncomputable def ravg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `F(x) conj F(x + h)`. -/
noncomputable def dlt (F : G → ℂ) (h : G) : G → ℂ := fun x => F x * conj (F (x + h))

/-- `||F||_{U^m}^{2^m}`. -/
noncomputable def gS : ℕ → (G → ℂ) → ℂ
  | 0, F => avg F
  | m + 1, F => avg fun h => gS m (dlt F h)

section avg

variable {α β : Type*} [Fintype α] [Fintype β]

theorem avg_congr {f g : α → ℂ} (h : ∀ x, f x = g x) : avg f = avg g := by
  unfold avg; rw [funext h]

theorem norm_avg_le (f : α → ℂ) : ‖avg f‖ ≤ ravg fun x => ‖f x‖ := by
  unfold avg ravg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem avg_prod (f : α × β → ℂ) : avg f = avg fun a => avg fun b => f (a, b) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem avg_equiv (e : α ≃ β) (f : β → ℂ) : avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

theorem ravg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : ravg f ≤ ravg g := by
  unfold ravg
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

theorem ravg_const [Nonempty α] (c : ℝ) : ravg (fun _ : α => c) = c := by
  unfold ravg
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem re_avg (f : α → ℂ) : (avg f).re = ravg fun x => (f x).re := by
  unfold avg ravg
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]

/-- Power mean: `(E f)^n <= E f^n` for `f >= 0` and `n >= 1`. -/
theorem ravg_pow_le [Nonempty α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    ravg f ^ (n + 1) ≤ ravg fun x => f x ^ (n + 1) := by
  unfold ravg
  have h := pow_sum_div_card_le_sum_pow (s := univ) (f := f) (fun x _ => hf x) n
  have c0 : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [card_univ] at h
  rw [mul_pow, inv_pow]
  calc ((Fintype.card α : ℝ) ^ (n + 1))⁻¹ * (∑ x, f x) ^ (n + 1)
      = (Fintype.card α : ℝ)⁻¹ * ((∑ x, f x) ^ (n + 1) / (Fintype.card α : ℝ) ^ n) := by
        field_simp; ring
    _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ x, f x ^ (n + 1) :=
        mul_le_mul_of_nonneg_left h (by positivity)

end avg

omit [DecidableEq G] in
theorem avg_translate (f : G → ℂ) (a : G) : avg (fun x => f (x + a)) = avg f :=
  avg_equiv (Equiv.addRight a) f

theorem gS_translate (m : ℕ) : ∀ (F : G → ℂ) (a : G), gS m (fun x => F (x + a)) = gS m F := by
  induction m with
  | zero => intro F a; exact avg_translate F a
  | succ m ih =>
    intro F a
    show (avg fun h => gS m (dlt (fun x => F (x + a)) h)) = avg fun h => gS m (dlt F h)
    refine avg_congr fun h => ?_
    have : dlt (fun x => F (x + a)) h = fun x => dlt F h (x + a) := by
      funext x; simp only [dlt]; rw [add_right_comm]
    rw [this, ih]

omit [DecidableEq G] in
/-- `gS 1 F = |E F|^2`. -/
theorem gS_one (F : G → ℂ) : gS 1 F = avg F * conj (avg F) := by
  set c := (Fintype.card G : ℂ)⁻¹
  have L : gS 1 F = c * c * ∑ h : G, ∑ x : G, F x * conj (F (x + h)) := by
    show (avg fun h => avg (dlt F h)) = _
    simp only [avg, dlt, mul_sum]
    exact sum_congr rfl fun h _ => sum_congr rfl fun x _ => by ring
  have R : avg F * conj (avg F) = c * c * ((∑ x, F x) * ∑ y, conj (F y)) := by
    simp only [avg, map_mul, map_sum, map_inv₀, Complex.conj_natCast]; ring
  have e : ∀ x : G, ∑ h : G, conj (F (x + h)) = ∑ y, conj (F y) := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  rw [L, R, sum_comm, sum_mul]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← e x, mul_sum]

theorem avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    (avg fun a => avg fun b => f a b) = avg fun b => avg fun a => f a b := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

theorem avg_mul_left {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    avg (fun a => c * f a) = c * avg f := by
  unfold avg; rw [← mul_sum]; ring

theorem avg_mul_conj {α : Type*} [Fintype α] (f : α → ℂ) :
    avg f * conj (avg f) = avg fun a => avg fun b => f a * conj (f b) := by
  unfold avg
  simp only [map_mul, map_sum, map_inv₀, Complex.conj_natCast]
  rw [show ∀ (c x y : ℂ), c * x * (c * y) = c * c * (x * y) from fun c x y => by ring,
    sum_mul_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 800000 in
/-- LEMMA1.md Lemma 3.5 (box inequality). -/
theorem box : ∀ (m : ℕ) (F : G → ℂ) (g : Fin (m + 1) → (Fin (m + 1) → G) → ℂ),
    (∀ i t, ‖g i t‖ ≤ 1) → (∀ i t s, g i (Function.update t i s) = g i t) →
    ‖avg (fun t : Fin (m + 1) → G => F (∑ i, t i) * ∏ i, g i t)‖ ^ (2 ^ (m + 1)) ≤
      (gS (m + 1) F).re := by
  have : Nonempty G := ⟨0⟩
  intro m
  induction m with
  | zero =>
    intro F g hg hgi
    set c := g 0 (fun _ => 0)
    have hc : ∀ t : Fin 1 → G, g 0 t = c := by
      intro t
      have : t = Function.update (fun _ => 0) 0 (t 0) := by
        funext i; rw [Fin.fin_one_eq_zero i]; simp
      rw [this, hgi]
    have e : avg (fun t : Fin 1 → G => F (∑ i, t i) * ∏ i, g i t) = c * avg F := by
      rw [← avg_mul_left, ← avg_equiv (Equiv.funUnique (Fin 1) G).symm]
      refine avg_congr fun x => ?_
      simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero,
        mul_one, add_zero]
      have := hc ((Equiv.funUnique (Fin 1) G).symm x)
      erw [this]; simp [Equiv.funUnique]; ring
    rw [e, gS_one, ← norm_sq_eq_re, norm_mul]
    have := hg 0 (fun _ => 0)
    have h0 := norm_nonneg (avg F)
    show (‖c‖ * ‖avg F‖) ^ 2 ≤ ‖avg F‖ ^ 2
    have : ‖c‖ * ‖avg F‖ ≤ ‖avg F‖ := by nlinarith [norm_nonneg c]
    exact pow_le_pow_left₀ (by positivity) this 2
  | succ m ih =>
    intro F g hg hgi
    set N := 2 ^ (m + 1)
    -- split t = cons s t'
    set y : (Fin (m + 1) → G) → ℂ := fun t' =>
      avg fun s => F (s + ∑ j, t' j) * ∏ j : Fin (m + 1), g j.succ (Fin.cons s t')
    set a : (Fin (m + 1) → G) → ℂ := fun t' => g 0 (Fin.cons 0 t')
    have split : avg (fun t : Fin (m + 2) → G => F (∑ i, t i) * ∏ i, g i t) =
        avg fun t' => a t' * y t' := by
      rw [← avg_equiv (Fin.consEquiv fun _ : Fin (m + 2) => G), avg_prod, avg_comm]
      refine avg_congr fun t' => ?_
      rw [← avg_mul_left]
      refine avg_congr fun s => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      have : g 0 (Fin.cons s t') = a t' := by
        simp only [a]
        rw [← hgi 0 (Fin.cons 0 t') s, Fin.update_cons_zero]
      rw [this]; ring
    -- the inner averages after Cauchy-Schwarz
    set Z : G → G → ℂ := fun s h => avg fun t' : Fin (m + 1) → G =>
      dlt F h (∑ j, t' j + s) * ∏ j : Fin (m + 1),
        (g j.succ (Fin.cons s t') * conj (g j.succ (Fin.cons (s + h) t')))
    have hZ : ∀ s h, ‖Z s h‖ ^ N ≤ (gS (m + 1) (dlt F h)).re := by
      intro s h
      have := ih (fun u => dlt F h (u + s))
        (fun j t' => g j.succ (Fin.cons s t') * conj (g j.succ (Fin.cons (s + h) t')))
        (fun j t' => by
          rw [norm_mul, Complex.norm_conj]
          have := hg j.succ (Fin.cons s t'); have := hg j.succ (Fin.cons (s + h) t')
          nlinarith [norm_nonneg (g j.succ (Fin.cons s t'))])
        (fun j t' r => by
          simp only [Fin.cons_update, hgi])
      rw [gS_translate] at this
      exact this
    have ysq : ∀ t', ‖y t'‖ ^ 2 = (avg fun s => avg fun h =>
        dlt F h (∑ j, t' j + s) * ∏ j : Fin (m + 1),
          (g j.succ (Fin.cons s t') * conj (g j.succ (Fin.cons (s + h) t')))).re := by
      intro t'
      rw [norm_sq_eq_re, avg_mul_conj]
      congr 1
      refine avg_congr fun s => ?_
      rw [← avg_translate _ s]
      refine avg_congr fun h => ?_
      simp only [dlt, map_mul, map_prod]
      rw [show h + s + ∑ j, t' j = ∑ j, t' j + s + h by abel,
        show s + ∑ j, t' j = ∑ j, t' j + s by abel, add_comm h s, prod_mul_distrib]
      ring
    -- chain of inequalities
    have step1 : ‖avg fun t' => a t' * y t'‖ ≤ ravg fun t' => ‖y t'‖ := by
      refine (norm_avg_le _).trans (ravg_mono fun t' => ?_)
      rw [norm_mul]
      have := hg 0 (Fin.cons 0 t')
      nlinarith [norm_nonneg (y t'), norm_nonneg (a t')]
    have step2 : (ravg fun t' => ‖y t'‖) ^ 2 ≤ ravg fun t' => ‖y t'‖ ^ 2 :=
      ravg_pow_le (fun t' => norm_nonneg _) 1
    have step3 : (ravg fun t' => ‖y t'‖ ^ 2) ≤ ravg fun s => ravg fun h => ‖Z s h‖ := by
      have e : (ravg fun t' => ‖y t'‖ ^ 2) = (avg fun s => avg fun h => Z s h).re := by
        simp only [ysq, ← re_avg]
        congr 1
        rw [avg_comm]
        refine avg_congr fun s => ?_
        rw [avg_comm]
      rw [e]
      refine (Complex.re_le_norm _).trans ((norm_avg_le _).trans (ravg_mono fun s => ?_))
      exact norm_avg_le _
    have step4 : (ravg fun s => ravg fun h => ‖Z s h‖) ^ N ≤
        ravg fun s => ravg fun h => ‖Z s h‖ ^ N := by
      have hN : N = (N - 1) + 1 := by have : 1 ≤ N := Nat.one_le_two_pow; omega
      rw [hN]
      refine (ravg_pow_le (fun s => ?_) _).trans (ravg_mono fun s => ravg_pow_le (fun h => norm_nonneg _) _)
      unfold ravg; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
    have step5 : (ravg fun s => ravg fun h => ‖Z s h‖ ^ N) ≤ (gS (m + 2) F).re := by
      have : (gS (m + 2) F).re = ravg fun _ : G => ravg fun h => (gS (m + 1) (dlt F h)).re := by
        rw [ravg_const]
        show (avg fun h => gS (m + 1) (dlt F h)).re = _
        rw [re_avg]
      rw [this]
      exact ravg_mono fun s => ravg_mono fun h => hZ s h
    rw [split]
    have h0 : 0 ≤ ‖avg fun t' => a t' * y t'‖ := norm_nonneg _
    have r0 : 0 ≤ ravg fun t' => ‖y t'‖ := by
      unfold ravg; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
    have sq : ‖avg fun t' => a t' * y t'‖ ^ 2 ≤ ravg fun s => ravg fun h => ‖Z s h‖ :=
      ((pow_le_pow_left₀ h0 step1 2).trans step2).trans step3
    calc ‖avg fun t' => a t' * y t'‖ ^ (2 ^ (m + 2)) = (‖avg fun t' => a t' * y t'‖ ^ 2) ^ N := by
          rw [← pow_mul]; congr 1; simp only [N]; ring
      _ ≤ (ravg fun s => ravg fun h => ‖Z s h‖) ^ N := pow_le_pow_left₀ (by positivity) sq N
      _ ≤ _ := step4.trans step5

end Review.Lemma1
