/- Source: claude-review-cutoff, ReviewGolay.lean. -/
import Mathlib.Algebra.Polynomial.Laurent
import ButsonTowers.ShortIntervalTheorem
import Young.GolayCertificate
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Binary Golay pairs at every length 2^a 10^b 26^c (claude-review-cutoff)

A sequence is a `List ℤ`; `poly l = Σ l_i T^i` in `ℤ[T;T⁻¹]`.
A binary Golay pair of length `n` is two ±1 lists of length `n` with
`A A* + B B* = 2n`, where `*` is `LaurentPolynomial.invert` (T ↦ T⁻¹).
This is equivalent to the vanishing of the summed aperiodic
autocorrelations at every nonzero shift (coefficient of `T^k`).

* The pairs of lengths 2, 10, 26 are checked by kernel `decide` through a
  computable convolution `conv` with `poly (conv u v) = poly u * poly v`.
* Turyn's product: pairs of lengths `m`, `n` give a pair of length `mn`.
* Hence pairs exist at every length `2^a 10^b 26^c`.
-/

open LaurentPolynomial

namespace ReviewGolay

abbrev LP := LaurentPolynomial ℤ

noncomputable def poly : List ℤ → LP
  | [] => 0
  | x :: l => C x + T 1 * poly l

lemma T_mul_T (i j : ℤ) : (T i : LP) * T j = T (i + j) := (T_add i j).symm

lemma poly_append (u v : List ℤ) :
    poly (u ++ v) = poly u + T u.length * poly v := by
  induction u with
  | nil => simp [poly, T_zero]
  | cons x u ih =>
    simp only [List.cons_append, poly, ih, List.length_cons]
    rw [mul_add, ← mul_assoc, T_mul_T]
    push_cast; ring_nf

lemma poly_reverse (l : List ℤ) :
    poly l.reverse = T ((l.length : ℤ) - 1) * invert (poly l) := by
  induction l with
  | nil => simp [poly]
  | cons x l ih =>
    rw [List.reverse_cons, poly_append, ih]
    simp only [poly, List.length_reverse, List.length_cons, map_add, map_mul,
      invert_C, invert_T, mul_zero, add_zero]
    have h1 : (T ((l.length : ℤ) - 1) : LP) = T (l.length : ℤ) * T (-1) := by
      rw [T_mul_T]; ring_nf
    have h2 : (T (((l.length + 1 : ℕ) : ℤ) - 1) : LP) = T (l.length : ℤ) := by
      congr 1; push_cast; ring
    rw [h1, h2]; ring

/-! ## A computable convolution with a correctness proof -/

def addL : List ℤ → List ℤ → List ℤ
  | [], v => v
  | u, [] => u
  | x :: u, y :: v => (x + y) :: addL u v

def conv : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: u, v => addL (v.map (x * ·)) (0 :: conv u v)

lemma poly_addL : ∀ u v : List ℤ, poly (addL u v) = poly u + poly v
  | [], v => by simp [addL, poly]
  | x :: u, [] => by simp [addL, poly]
  | x :: u, y :: v => by
    simp only [addL, poly, poly_addL u v, map_add]; ring

lemma poly_map_mul (x : ℤ) : ∀ v : List ℤ, poly (v.map (x * ·)) = C x * poly v
  | [] => by simp [poly]
  | y :: v => by
    simp only [List.map_cons, poly, poly_map_mul x v, map_mul]; ring

lemma poly_conv : ∀ u v : List ℤ, poly (conv u v) = poly u * poly v
  | [], v => by simp [conv, poly]
  | x :: u, v => by
    simp only [conv, poly_addL, poly_map_mul, poly, poly_conv u v, map_zero]
    ring

lemma poly_replicate_zero (k : ℕ) : poly (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, poly, ih]

/-! ## Golay pairs -/

def IsPM (l : List ℤ) : Prop := ∀ x ∈ l, x = 1 ∨ x = -1

instance (l : List ℤ) : Decidable (IsPM l) := by unfold IsPM; infer_instance

structure Golay (a b : List ℤ) : Prop where
  len : a.length = b.length
  pos : 0 < a.length
  pa : IsPM a
  pb : IsPM b
  comp : poly a * invert (poly a) + poly b * invert (poly b) = C (2 * (a.length : ℤ))

/-- The finite check: the summed convolutions with the reversals are
`2n` at the centre and zero elsewhere. -/
def check (a b : List ℤ) : Bool :=
  let n := a.length
  decide (addL (conv a a.reverse) (conv b b.reverse)
    = List.replicate (n - 1) 0 ++ [2 * (n : ℤ)] ++ List.replicate (n - 1) 0)

theorem golay_of_check (a b : List ℤ) (hl : a.length = b.length)
    (hp : 0 < a.length) (ha : IsPM a) (hb : IsPM b) (h : check a b = true) :
    Golay a b := by
  refine ⟨hl, hp, ha, hb, ?_⟩
  simp only [check, decide_eq_true_eq] at h
  set k : ℤ := (a.length : ℤ) - 1 with hkdef
  have e : poly a * poly a.reverse + poly b * poly b.reverse
      = T k * C (2 * (a.length : ℤ)) := by
    have := congrArg poly h
    rw [poly_addL, poly_conv, poly_conv] at this
    rw [this, poly_append, poly_append, poly_replicate_zero]
    have hk : ((a.length - 1 : ℕ) : ℤ) = k := by simp [hkdef]; omega
    simp only [poly, List.length_replicate, hk, mul_zero, add_zero, zero_add]
  rw [poly_reverse, poly_reverse, ← hl] at e
  have hinv : (T (-k) : LP) * T k = 1 := by rw [T_mul_T]; simp [T_zero]
  have key : T k * (poly a * invert (poly a) + poly b * invert (poly b))
      = T k * C (2 * (a.length : ℤ)) := by
    rw [← e]; ring
  calc poly a * invert (poly a) + poly b * invert (poly b)
      = T (-k) * (T k * (poly a * invert (poly a) + poly b * invert (poly b))) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = C (2 * (a.length : ℤ)) := by rw [key, ← mul_assoc, hinv, one_mul]

def a2 : List ℤ := [1, 1]
def b2 : List ℤ := [1, -1]
def a10 : List ℤ := [1, 1, -1, 1, -1, 1, -1, -1, 1, 1]
def b10 : List ℤ := [1, 1, -1, 1, 1, 1, 1, 1, -1, -1]
def a26 : List ℤ :=
  [1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1,
   -1, 1, 1, 1]
def b26 : List ℤ :=
  [1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1,
   1, -1, -1, -1]

theorem golay2 : Golay a2 b2 :=
  golay_of_check _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem golay10 : Golay a10 b10 :=
  golay_of_check _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem golay26 : Golay a26 b26 :=
  golay_of_check _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Turyn's product -/

/-- Stride substitution `T ↦ T^n` as a ring homomorphism. -/
noncomputable def sub (n : ℤ) : LP →+* LP :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft n)

lemma sub_T (n k : ℤ) : sub n (T k) = T (n * k) := by
  simp only [sub, AddMonoidAlgebra.mapDomainRingHom_apply]
  unfold T
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

lemma sub_C (n : ℤ) (x : ℤ) : sub n (C x) = C x := by
  rw [← single_eq_C]
  simp only [sub, AddMonoidAlgebra.mapDomainRingHom_apply]
  rw [AddMonoidAlgebra.mapDomain_single]
  simp

lemma inv_inv' (p : LP) : invert (invert p) = p := by
  have := (invert (R := ℤ)).symm_apply_apply p
  rwa [invert_symm] at this

lemma sub_invert (n : ℤ) (p : LP) : sub n (invert p) = invert (sub n p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T k x =>
    simp only [map_mul, invert_C, invert_T, sub_C, sub_T]
    congr 2; ring

/-- Stretched polynomial `Σ l_i T^(n i)`. -/
noncomputable def polyS (n : ℕ) : List ℤ → LP
  | [] => 0
  | x :: l => C x + T n * polyS n l

lemma polyS_eq (n : ℕ) (l : List ℤ) : polyS n l = sub n (poly l) := by
  induction l with
  | nil => simp [polyS, poly]
  | cons x l ih => simp [polyS, poly, ih, sub_T]

def block (S U : List ℤ) (x y : ℤ) : List ℤ := List.zipWith (fun s t => x * s + y * t) S U

lemma poly_block : ∀ (S U : List ℤ), S.length = U.length → ∀ x y : ℤ,
    poly (block S U x y) = C x * poly S + C y * poly U
  | [], [], _, x, y => by simp [block, poly]
  | s :: S, u :: U, h, x, y => by
    have := poly_block S U (by simpa using h) x y
    simp only [block, List.zipWith_cons_cons, poly] at this ⊢
    rw [this]; simp only [map_add, map_mul]; ring
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

lemma length_block (S U : List ℤ) (h : S.length = U.length) (x y : ℤ) :
    (block S U x y).length = S.length := by simp [block, h]

/-- Concatenate the blocks `x_i S + y_i U`. -/
def turyn (S U : List ℤ) : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => block S U x y ++ turyn S U xs ys
  | _, _ => []

lemma poly_turyn (S U : List ℤ) (h : S.length = U.length) :
    ∀ xs ys : List ℤ, xs.length = ys.length →
    poly (turyn S U xs ys) = polyS S.length xs * poly S + polyS S.length ys * poly U
  | [], [], _ => by simp [turyn, poly, polyS]
  | x :: xs, y :: ys, hl => by
    simp only [turyn, poly_append, length_block S U h, poly_block S U h,
      poly_turyn S U h xs ys (by simpa using hl), polyS]
    ring
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

lemma length_turyn (S U : List ℤ) (h : S.length = U.length) :
    ∀ xs ys : List ℤ, xs.length = ys.length →
    (turyn S U xs ys).length = xs.length * S.length
  | [], [], _ => by simp [turyn]
  | x :: xs, y :: ys, hl => by
    simp only [turyn, List.length_append, length_block S U h,
      length_turyn S U h xs ys (by simpa using hl), List.length_cons]
    ring
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

def half (op : ℤ → ℤ → ℤ) (c d : List ℤ) : List ℤ :=
  List.zipWith (fun x y => op x y / 2) c d

lemma pm_half_entries {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    2 * ((x + y) / 2) = x + y ∧ 2 * ((x - y) / 2) = x - y ∧
    (((x + y) / 2 = 0 ∧ ((x - y) / 2 = 1 ∨ (x - y) / 2 = -1)) ∨
     ((x - y) / 2 = 0 ∧ ((x + y) / 2 = 1 ∨ (x + y) / 2 = -1))) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

lemma poly_half (c d : List ℤ) (hl : c.length = d.length) (hc : IsPM c)
    (hd : IsPM d) :
    C 2 * poly (half (· + ·) c d) = poly c + poly d ∧
    C 2 * poly (half (· - ·) c d) = poly c - poly d := by
  induction c generalizing d with
  | nil => cases d <;> simp_all [half, poly]
  | cons x c ih =>
    cases d with
    | nil => simp at hl
    | cons y d =>
      have hx := hc x (by simp)
      have hy := hd y (by simp)
      obtain ⟨e1, e2, -⟩ := pm_half_entries hx hy
      obtain ⟨i1, i2⟩ := ih d (by simpa using hl)
        (fun z hz => hc z (by simp [hz])) (fun z hz => hd z (by simp [hz]))
      simp only [half, List.zipWith_cons_cons, poly] at i1 i2 ⊢
      constructor
      · rw [mul_add, ← mul_assoc, mul_comm (C 2) (T 1), mul_assoc, i1,
          ← map_mul, e1, map_add]; ring
      · rw [mul_add, ← mul_assoc, mul_comm (C 2) (T 1), mul_assoc, i2,
          ← map_mul, e2, map_sub]; ring

lemma pm_block (S U : List ℤ) (c d : List ℤ) (hS : S = half (· + ·) c d)
    (hU : U = half (· - ·) c d) (hl : c.length = d.length) (hc : IsPM c)
    (hd : IsPM d) (x y : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    IsPM (block S U x y) := by
  subst hS hU
  induction c generalizing d with
  | nil => simp [block, half, IsPM]
  | cons u c ih =>
    cases d with
    | nil => simp at hl
    | cons v d =>
      intro z hz
      simp only [block, half, List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · obtain ⟨-, -, h⟩ := pm_half_entries (hc u (by simp)) (hd v (by simp))
        rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0] <;>
          rcases h1 with h1 | h1 <;> rw [h1] <;>
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      · exact ih d (by simpa using hl) (fun w hw => hc w (by simp [hw]))
          (fun w hw => hd w (by simp [hw])) z hz

lemma pm_turyn (S U c d : List ℤ) (hS : S = half (· + ·) c d)
    (hU : U = half (· - ·) c d) (hl : c.length = d.length) (hc : IsPM c)
    (hd : IsPM d) : ∀ xs ys : List ℤ, IsPM xs → IsPM ys → IsPM (turyn S U xs ys)
  | x :: xs, y :: ys, hx, hy => by
    intro z hz
    simp only [turyn, List.mem_append] at hz
    rcases hz with hz | hz
    · exact pm_block S U c d hS hU hl hc hd x y (hx x (by simp)) (hy y (by simp)) z hz
    · exact pm_turyn S U c d hS hU hl hc hd xs ys
        (fun w hw => hx w (by simp [hw])) (fun w hw => hy w (by simp [hw])) z hz
  | [], _, _, _ => by simp [turyn, IsPM]
  | _ :: _, [], _, _ => by simp [turyn, IsPM]

lemma isPM_reverse {l : List ℤ} (h : IsPM l) : IsPM l.reverse :=
  fun x hx => h x (List.mem_reverse.mp hx)

lemma isPM_neg {l : List ℤ} (h : IsPM l) : IsPM (l.map (- ·)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rcases h y hy with rfl | rfl <;> simp

lemma poly_neg (l : List ℤ) : poly (l.map (- ·)) = - poly l := by
  induction l with
  | nil => simp [poly]
  | cons x l ih => simp [poly, ih]; ring

lemma polyS_neg (n : ℕ) (l : List ℤ) : polyS n (l.map (- ·)) = - polyS n l := by
  rw [polyS_eq, polyS_eq, poly_neg, map_neg]

lemma invert_T_mul (k : ℤ) : (T k : LP) * invert (T k) = 1 := by
  rw [invert_T, T_mul_T]; simp [T_zero]

/-- Turyn's product rule. -/
theorem turyn_golay {a b c d : List ℤ} (hab : Golay a b) (hcd : Golay c d) :
    Golay (turyn (half (· + ·) c d) (half (· - ·) c d) a b.reverse)
          (turyn (half (· + ·) c d) (half (· - ·) c d) b (a.reverse.map (- ·))) := by
  set S := half (· + ·) c d with hS
  set U := half (· - ·) c d with hU
  have hSl : S.length = c.length := by simp [hS, half, hcd.len]
  have hSU : S.length = U.length := by simp [hS, hU, half]
  have hlb : a.length = b.reverse.length := by simp [hab.len]
  have hla : b.length = (a.reverse.map (- ·)).length := by simp [hab.len]
  have lenE := length_turyn S U hSU a b.reverse hlb
  have lenF := length_turyn S U hSU b _ hla
  refine ⟨by rw [lenE, lenF, hab.len], ?_, ?_, ?_, ?_⟩
  · rw [lenE, hSl]; exact Nat.mul_pos hab.pos hcd.pos
  · exact pm_turyn S U c d hS hU hcd.len hcd.pa hcd.pb _ _ hab.pa (isPM_reverse hab.pb)
  · exact pm_turyn S U c d hS hU hcd.len hcd.pa hcd.pb _ _ hab.pb
      (isPM_neg (isPM_reverse hab.pa))
  -- the Gram identity
  rw [lenE, poly_turyn S U hSU _ _ hlb, poly_turyn S U hSU _ _ hla, polyS_neg]
  rw [polyS_eq, polyS_eq, polyS_eq, polyS_eq, poly_reverse, poly_reverse]
  obtain ⟨hs, hu⟩ := poly_half c d hcd.len hcd.pa hcd.pb
  rw [← hS] at hs; rw [← hU] at hu
  set n : ℕ := S.length
  set m : ℕ := a.length
  have hbm : b.length = m := hab.len.symm
  rw [hbm]
  set A := sub n (poly a)
  set B := sub n (poly b)
  have hA : A * invert A + B * invert B = C (2 * (m : ℤ)) := by
    have := congrArg (sub n) hab.comp
    rw [map_add, map_mul, map_mul, sub_invert, sub_invert, sub_C] at this
    exact this
  have hC : poly c * invert (poly c) + poly d * invert (poly d)
      = C (2 * (n : ℤ)) := by rw [hcd.comp, ← hSl]
  set X : LP := sub n (T ((m : ℤ) - 1))
  have hX : X * invert X = 1 := by simp only [X, sub_T]; exact invert_T_mul _
  have hRA : sub n (T ((m : ℤ) - 1) * invert (poly a)) = X * invert A := by
    rw [map_mul, sub_invert]
  have hRB : sub n (T ((m : ℤ) - 1) * invert (poly b)) = X * invert B := by
    rw [map_mul, sub_invert]
  rw [hRA, hRB]
  set P := poly S
  set Q := poly U
  -- 4 (P P* + Q Q*) = 2 (c c* + d d*) = 4n
  have hPQ : C 4 * (P * invert P + Q * invert Q) = C 4 * C (n : ℤ) := by
    have e1 : C 2 * P = poly c + poly d := hs
    have e2 : C 2 * Q = poly c - poly d := hu
    have i1 : C 2 * invert P = invert (poly c) + invert (poly d) := by
      rw [← invert_C, ← map_mul, e1, map_add]
    have i2 : C 2 * invert Q = invert (poly c) - invert (poly d) := by
      rw [← invert_C, ← map_mul, e2, map_sub]
    have : C 4 * (P * invert P + Q * invert Q)
        = (C 2 * P) * (C 2 * invert P) + (C 2 * Q) * (C 2 * invert Q) := by
      rw [show (C 4 : LP) = C 2 * C 2 by rw [← map_mul]; norm_num]; ring
    rw [this, e1, e2, i1, i2]
    have : (poly c + poly d) * (invert (poly c) + invert (poly d)) +
        (poly c - poly d) * (invert (poly c) - invert (poly d))
        = C 2 * (poly c * invert (poly c) + poly d * invert (poly d)) := by
      simp only [map_ofNat]; ring
    rw [this, hC, ← map_mul, ← map_mul]; congr 1; ring
  have hPQ' : P * invert P + Q * invert Q = C (n : ℤ) := by
    have h4 : (C 4 : LP) = (4 : ℤ) • (1 : LP) := by
      rw [← map_one C, ← map_zsmul, smul_eq_mul, mul_one]
    rw [h4, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul] at hPQ
    exact smul_right_injective LP (by norm_num : (4 : ℤ) ≠ 0) hPQ
  -- expand
  have hmn : (C (2 * ((m * n : ℕ) : ℤ)) : LP) = C (2 * (m : ℤ)) * C (n : ℤ) := by
    rw [← map_mul]; congr 1; push_cast; ring
  rw [hmn]
  simp only [map_add, map_mul, map_neg, inv_inv']
  have hA' : A * invert A + B * invert B = C 2 * C (m : ℤ) := by rw [hA, map_mul]
  linear_combination (P * invert P + X * invert X * (Q * invert Q)) * hA'
    + C 2 * C (m : ℤ) * hPQ' + C 2 * C (m : ℤ) * (Q * invert Q) * hX

def a1 : List ℤ := [1]
theorem golay1 : Golay a1 a1 :=
  golay_of_check _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem golay_mul {a b c d : List ℤ} (hab : Golay a b) (hcd : Golay c d) :
    ∃ e f, Golay e f ∧ e.length = a.length * c.length := by
  refine ⟨_, _, turyn_golay hab hcd, ?_⟩
  have hSU : (half (· + ·) c d).length = (half (· - ·) c d).length := by simp [half]
  rw [length_turyn _ _ hSU a b.reverse (by simp [hab.len])]
  simp [half, hcd.len]

/-- Binary Golay pairs exist at every length `2^x 10^y 26^z`. -/
theorem golay_exists (x y z : ℕ) :
    ∃ a b, Golay a b ∧ a.length = 2 ^ x * 10 ^ y * 26 ^ z := by
  induction z with
  | succ z ih =>
    obtain ⟨a, b, h, hl⟩ := ih
    obtain ⟨e, f, h', hl'⟩ := golay_mul h golay26
    exact ⟨e, f, h', by rw [hl', hl]; simp [a26]; ring⟩
  | zero =>
    induction y with
    | succ y ih =>
      obtain ⟨a, b, h, hl⟩ := ih
      obtain ⟨e, f, h', hl'⟩ := golay_mul h golay10
      exact ⟨e, f, h', by rw [hl', hl]; simp [a10]; ring⟩
    | zero =>
      induction x with
      | zero => exact ⟨a1, a1, golay1, by simp [a1]⟩
      | succ x ih =>
        obtain ⟨a, b, h, hl⟩ := ih
        obtain ⟨e, f, h', hl'⟩ := golay_mul h golay2
        exact ⟨e, f, h', by rw [hl', hl]; simp [a2]; ring⟩

/-- golay.tex Sec. 1: the polynomial matrix [[A, B], [-B#, A#]] with
`M# = T^(g-1) M*` has Gram matrix `2g I` (entries of `V* V`). -/
theorem golay_packet_gram {a b : List ℤ} (h : Golay a b) :
    let g : ℤ := a.length
    let A := poly a
    let B := poly b
    let As := T (g - 1) * invert A
    let Bs := T (g - 1) * invert B
    invert A * A + invert (-Bs) * (-Bs) = C (2 * g) ∧
    invert A * B + invert (-Bs) * As = 0 ∧
    invert B * B + invert As * As = C (2 * g) := by
  intro g A B As Bs
  have hT : (T (g - 1) : LP) * invert (T (g - 1)) = 1 := invert_T_mul _
  have hc : A * invert A + B * invert B = C 2 * C g := by
    rw [← map_mul]; exact h.comp
  simp only [As, Bs, map_mul, map_neg, inv_inv']
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hc + (B * invert B) * hT
  · linear_combination (-(invert A * B)) * hT
  · linear_combination hc + (A * invert A) * hT

/-! ## From the Laurent identity to aperiodic autocorrelations -/

lemma coeff_T1_mul (R : LP) (k : ℤ) : (T 1 * R).coeff k = R.coeff (k - 1) := by
  rw [T_mul]; unfold T
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

lemma coeff_C_mul (x : ℤ) (R : LP) (k : ℤ) : (C x * R).coeff k = x * R.coeff k := by
  rw [← smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

lemma coeff_poly_mul : ∀ (l : List ℤ) (Q : LP) (k : ℤ),
    (poly l * Q).coeff k = ∑ i ∈ Finset.range l.length, l.getD i 0 * Q.coeff (k - i)
  | [], Q, k => by simp [poly]
  | x :: l, Q, k => by
    have ih := coeff_poly_mul l Q (k - 1)
    simp only [poly, add_mul, mul_assoc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul, coeff_T1_mul, ih, List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.cast_zero, sub_zero]
    rw [add_comm]; congr 1
    apply Finset.sum_congr rfl; intro i _; congr 2; push_cast; ring

lemma coeff_poly (l : List ℤ) (k : ℕ) : (poly l).coeff (k : ℤ) = l.getD k 0 := by
  have := coeff_poly_mul l 1 k
  rw [mul_one] at this
  rw [this]
  have h1 : ∀ i, (1 : LP).coeff ((k : ℤ) - i) = if i = k then 1 else 0 := by
    intro i
    rw [← map_one C, C_apply]
    by_cases h : i = k <;> simp [h, sub_eq_zero]
    omega
  simp only [h1, mul_ite, mul_one, mul_zero, Nat.cast_inj, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

/-- Complementarity at shift `s ≥ 1`: summed autocorrelations vanish. -/
theorem golay_acorr {a b : List ℤ} (h : Golay a b) (s : ℕ) (hs : 1 ≤ s) :
    ∑ i ∈ Finset.range a.length,
      (a.getD i 0 * a.getD (i + s) 0 + b.getD i 0 * b.getD (i + s) 0) = 0 := by
  have hc := congrArg (fun p : LP => p.coeff (-(s : ℤ))) h.comp
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_poly_mul, invert_apply,
    C_apply] at hc
  have hs0 : (-(s : ℤ)) ≠ 0 := by omega
  rw [if_neg hs0] at hc
  have e : ∀ (l : List ℤ) (i : ℕ), (poly l).coeff (-(-(s : ℤ) - i)) = l.getD (i + s) 0 := by
    intro l i
    rw [show (-(-(s : ℤ) - i)) = ((i + s : ℕ) : ℤ) by push_cast; ring, coeff_poly]
  simp only [e] at hc
  rw [← h.len] at hc
  rw [Finset.sum_add_distrib]; exact hc

/-! ## The width-two packet certificate of the shared library -/

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalPacket

lemma fin1 (i j : Fin (2 ^ 0)) : i = j :=
  Fin.ext (by have h1 := i.isLt; have h2 := j.isLt; norm_num at h1 h2; omega)

/-- A 2x2 block matrix on `Fin (2^0) × Fin 2`. -/
def M2 (p q r s : ℚ) : Matrix (Fin (2 ^ 0) × Fin 2) (Fin (2 ^ 0) × Fin 2) ℚ :=
  fun i j => if i.2 = 0 then (if j.2 = 0 then p else q) else (if j.2 = 0 then r else s)

lemma M2_tmul (p q r s p' q' r' s' : ℚ) :
    (M2 p q r s).transpose * M2 p' q' r' s'
      = M2 (p * p' + r * r') (p * q' + r * s') (q * p' + s * r') (q * q' + s * s') := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, M2,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  fin_cases i2 <;> fin_cases j2 <;> simp

lemma M2_sum {ι : Type*} (u : Finset ι) (p q r s : ι → ℚ) :
    ∑ x ∈ u, M2 (p x) (q x) (r x) (s x)
      = M2 (∑ x ∈ u, p x) (∑ x ∈ u, q x) (∑ x ∈ u, r x) (∑ x ∈ u, s x) := by
  ext i j
  simp only [Matrix.sum_apply, M2]
  split_ifs <;> rfl

lemma M2_smul_one (c : ℚ) : c • (1 : Matrix (Fin (2 ^ 0) × Fin 2) (Fin (2 ^ 0) × Fin 2) ℚ)
    = M2 c 0 0 c := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  have : i1 = j1 := fin1 _ _
  subst this
  fin_cases i2 <;> fin_cases j2 <;> simp [M2]

lemma M2_zero : M2 0 0 0 0 = 0 := by ext i j; simp [M2]

lemma M2_twoColours (p q r s : ℚ) (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) : twoColours (M2 p q r s) := by
  intro row colour
  refine ⟨0, ?_, fun b hb => (hb (fin1 _ _)).elim⟩
  simp only [M2]
  split_ifs <;> assumption

lemma M2_transpose (p q r s : ℚ) : (M2 p q r s).transpose = M2 p r q s := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i2 <;> fin_cases j2 <;> simp [M2]

lemma pm_getD {l : List ℤ} (h : IsPM l) {i : ℕ} (hi : i < l.length) :
    ((l.getD i 0 : ℤ) : ℚ) = 1 ∨ ((l.getD i 0 : ℤ) : ℚ) = -1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rcases h _ (List.getElem_mem hi) with e | e <;> simp [e]

lemma pm_sq {l : List ℤ} (h : IsPM l) {i : ℕ} (hi : i < l.length) :
    ((l.getD i 0 : ℤ) : ℚ) * ((l.getD i 0 : ℤ) : ℚ) = 1 := by
  rcases pm_getD h hi with e | e <;> rw [e] <;> norm_num

/-- reflection on `range n`: `Σ_{i<n} F (n-1-i) = Σ_{i<n} F i`. -/
lemma refl_sum (n : ℕ) (F : ℕ → ℚ) :
    ∑ i ∈ Finset.range n, F (n - 1 - i) = ∑ i ∈ Finset.range n, F i :=
  Finset.sum_range_reflect F n

theorem packetAt_golay {a b : List ℤ} (h : Golay a b) (m : ℕ) (hm : a.length = m + 1) :
    PacketAt 1 (m + 1) := by
  set g := m + 1 with hg
  let A : ℕ → ℚ := fun i => ((a.getD i 0 : ℤ) : ℚ)
  let B : ℕ → ℚ := fun i => ((b.getD i 0 : ℤ) : ℚ)
  have hbl : b.length = g := by rw [← h.len, hm]
  have pA : ∀ i < g, A i = 1 ∨ A i = -1 := fun i hi => pm_getD h.pa (by omega)
  have pB : ∀ i < g, B i = 1 ∨ B i = -1 := fun i hi => pm_getD h.pb (by omega)
  have zA : ∀ i, g ≤ i → A i = 0 := fun i hi => by
    simp only [A]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; simp
  have zB : ∀ i, g ≤ i → B i = 0 := fun i hi => by
    simp only [B]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]; simp
  let tap : ZMod g → Matrix (Fin (2 ^ 0) × Fin 2) (Fin (2 ^ 0) × Fin 2) ℚ := fun t =>
    M2 (A t.val) (B t.val) (-B (g - 1 - t.val)) (A (g - 1 - t.val))
  have tval : ∀ t : ZMod g, t.val < g := fun t => ZMod.val_lt t
  have pm : ∀ t : ZMod g, twoColours (tap t) ∧ twoColours (tap t).transpose := by
    intro t
    have h1 := tval t
    have hn : ∀ x : ℚ, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
      intro x hx; rcases hx with rfl | rfl <;> norm_num
    refine ⟨M2_twoColours _ _ _ _ (pA _ h1) (pB _ h1) (hn _ (pB _ (by omega))) (pA _ (by omega)), ?_⟩
    simp only [tap]; rw [M2_transpose]
    exact M2_twoColours _ _ _ _ (pA _ h1) (hn _ (pB _ (by omega))) (pB _ h1) (pA _ (by omega))
  -- sums over ZMod g as sums over range g
  have zsum : ∀ F : ℕ → ℚ, ∑ t : ZMod g, F t.val = ∑ i ∈ Finset.range g, F i := by
    intro F
    show ∑ t : Fin (m + 1), F t.val = _
    exact Fin.sum_univ_eq_sum_range F (m + 1)
  have energy : ∑ t, (tap t).transpose * tap t = (2 * (g : ℚ)) • 1 := by
    simp only [tap, M2_tmul]
    rw [M2_sum, M2_smul_one]
    simp only [zsum (fun i => A i * A i + -B (g - 1 - i) * -B (g - 1 - i)),
      zsum (fun i => A i * B i + -B (g - 1 - i) * A (g - 1 - i)),
      zsum (fun i => B i * A i + A (g - 1 - i) * -B (g - 1 - i)),
      zsum (fun i => B i * B i + A (g - 1 - i) * A (g - 1 - i))]
    have sA : ∑ i ∈ Finset.range g, A i * A i = g := by
      rw [Finset.sum_congr rfl (fun i hi => pm_sq h.pa (by simp at hi; omega))]; simp
    have sB : ∑ i ∈ Finset.range g, B i * B i = g := by
      rw [Finset.sum_congr rfl (fun i hi => pm_sq h.pb (by simp at hi; omega))]; simp
    have rB : ∑ i ∈ Finset.range g, B (g - 1 - i) * B (g - 1 - i) = g := by
      rw [refl_sum g (fun i => B i * B i), sB]
    have rA : ∑ i ∈ Finset.range g, A (g - 1 - i) * A (g - 1 - i) = g := by
      rw [refl_sum g (fun i => A i * A i), sA]
    have rAB : ∑ i ∈ Finset.range g, B (g - 1 - i) * A (g - 1 - i)
        = ∑ i ∈ Finset.range g, A i * B i := by
      rw [refl_sum g (fun i => B i * A i)]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    congr 1
    · simp only [neg_mul_neg, Finset.sum_add_distrib, sA, rB]; ring
    · simp only [neg_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib, rAB, sub_self]
    · simp only [mul_neg, ← sub_eq_add_neg, Finset.sum_sub_distrib]
      rw [show ∑ i ∈ Finset.range g, A (g - 1 - i) * B (g - 1 - i)
          = ∑ i ∈ Finset.range g, B i * A i by
        rw [refl_sum g (fun i => A i * B i)]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
      ring
    · simp only [Finset.sum_add_distrib, sB, rA]; ring
  have lags : ∀ d : ZMod g, d ≠ 0 → forward tap d = 0 := by
    intro d hd
    set s := d.val with hsd
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · exact absurd ((ZMod.val_eq_zero d).mp h0) hd
      · exact h0
    have hsg : s < g := tval d
    -- the no-wrap condition and the shifted index
    have cond : ∀ x : ZMod g, (x.val < (x + d).val ↔ x.val + s < g) := by
      intro x
      rw [ZMod.val_add]
      have hx := tval x
      constructor
      · intro hlt
        by_contra hc
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hlt
        omega
      · intro hlt; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have shift : ∀ x : ZMod g, x.val + s < g → (x + d).val = x.val + s := by
      intro x hx
      rw [ZMod.val_add, Nat.mod_eq_of_lt hx]
    unfold forward
    have step1 : ∀ x : ZMod g, (if x.val < (x + d).val then (tap x).transpose * tap (x + d) else 0)
        = (if x.val + s < g then
            M2 (A x.val * A (x.val + s) + B (g - 1 - x.val) * B (g - 1 - (x.val + s)))
               (A x.val * B (x.val + s) - B (g - 1 - x.val) * A (g - 1 - (x.val + s)))
               (B x.val * A (x.val + s) - A (g - 1 - x.val) * B (g - 1 - (x.val + s)))
               (B x.val * B (x.val + s) + A (g - 1 - x.val) * A (g - 1 - (x.val + s)))
           else M2 0 0 0 0) := by
      intro x
      by_cases hx : x.val + s < g
      · rw [if_pos ((cond x).mpr hx), if_pos hx]
        simp only [tap, M2_tmul, shift x hx]
        congr 1 <;> ring
      · rw [if_neg (fun h' => hx ((cond x).mp h')), if_neg hx, M2_zero]
    rw [Finset.sum_congr rfl (fun x _ => step1 x)]
    simp only [← M2_zero]
    have ite_M2 : ∀ (c : Prop) [Decidable c] (p q r t : ℚ),
        (if c then M2 p q r t else M2 0 0 0 0)
          = M2 (if c then p else 0) (if c then q else 0) (if c then r else 0)
              (if c then t else 0) := by
      intro c _ p q r t; split_ifs <;> rfl
    simp only [ite_M2]
    try rw [M2_sum]
    try rw [← M2_zero]
    -- each entry is a sum over x with x + s < g
    have conv : ∀ F : ℕ → ℚ, ∑ x : ZMod g, (if x.val + s < g then F x.val else 0)
        = ∑ i ∈ Finset.range (g - s), F i := by
      intro F
      rw [zsum (fun i => if i + s < g then F i else 0), ← Finset.sum_filter]
      congr 1; ext i; simp; omega
    have c1 : ∑ x : ZMod g, (if x.val + s < g then A x.val * A (x.val + s) + B (g - 1 - x.val) * B (g - 1 - (x.val + s)) else 0)
        = ∑ i ∈ Finset.range (g - s), (A i * A (i + s) + B (g - 1 - i) * B (g - 1 - (i + s))) :=
      conv (fun i => A i * A (i + s) + B (g - 1 - i) * B (g - 1 - (i + s)))
    have c2 : ∑ x : ZMod g, (if x.val + s < g then A x.val * B (x.val + s) - B (g - 1 - x.val) * A (g - 1 - (x.val + s)) else 0)
        = ∑ i ∈ Finset.range (g - s), (A i * B (i + s) - B (g - 1 - i) * A (g - 1 - (i + s))) :=
      conv (fun i => A i * B (i + s) - B (g - 1 - i) * A (g - 1 - (i + s)))
    have c3 : ∑ x : ZMod g, (if x.val + s < g then B x.val * A (x.val + s) - A (g - 1 - x.val) * B (g - 1 - (x.val + s)) else 0)
        = ∑ i ∈ Finset.range (g - s), (B i * A (i + s) - A (g - 1 - i) * B (g - 1 - (i + s))) :=
      conv (fun i => B i * A (i + s) - A (g - 1 - i) * B (g - 1 - (i + s)))
    have c4 : ∑ x : ZMod g, (if x.val + s < g then B x.val * B (x.val + s) + A (g - 1 - x.val) * A (g - 1 - (x.val + s)) else 0)
        = ∑ i ∈ Finset.range (g - s), (B i * B (i + s) + A (g - 1 - i) * A (g - 1 - (i + s))) :=
      conv (fun i => B i * B (i + s) + A (g - 1 - i) * A (g - 1 - (i + s)))
    rw [c1, c2, c3, c4]
    -- reflection inside range (g - s): i ↦ g - s - 1 - i
    have refl : ∀ f h : ℕ → ℚ, ∑ i ∈ Finset.range (g - s), f (g - 1 - i) * h (g - 1 - (i + s))
        = ∑ i ∈ Finset.range (g - s), f (i + s) * h i := by
      intro f hh
      rw [← refl_sum (g - s) (fun i => f (i + s) * hh i)]
      apply Finset.sum_congr rfl; intro i hi; simp at hi
      congr 2 <;> omega
    -- autocorrelation identity restricted to range (g - s)
    have ac : ∑ i ∈ Finset.range (g - s), (A i * A (i + s) + B i * B (i + s)) = 0 := by
      have := golay_acorr h s hs1
      have hcast := congrArg (fun z : ℤ => (z : ℚ)) this
      simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_zero] at hcast
      rw [hm] at hcast
      rw [← hcast]
      symm
      rw [← Finset.sum_range_add_sum_Ico _ (show g - s ≤ g by omega)]
      have : ∑ i ∈ Finset.Ico (g - s) g, (A i * A (i + s) + B i * B (i + s)) = 0 := by
        apply Finset.sum_eq_zero; intro i hi; simp at hi
        rw [zA (i + s) (by omega), zB (i + s) (by omega)]; ring
      simp only [A, B] at this ⊢
      rw [this, add_zero]
    congr 1
    · rw [Finset.sum_add_distrib, refl B B]
      rw [← Finset.sum_add_distrib]
      rw [show ∑ i ∈ Finset.range (g - s), (A i * A (i + s) + B (i + s) * B i)
          = ∑ i ∈ Finset.range (g - s), (A i * A (i + s) + B i * B (i + s)) from
        Finset.sum_congr rfl (fun i _ => by ring)]
      exact ac
    · rw [Finset.sum_sub_distrib, refl B A]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro i _; ring
    · rw [Finset.sum_sub_distrib, refl A B]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intro i _; ring
    · rw [Finset.sum_add_distrib, refl A A]
      rw [← Finset.sum_add_distrib]
      rw [show ∑ i ∈ Finset.range (g - s), (B i * B (i + s) + A (i + s) * A i)
          = ∑ i ∈ Finset.range (g - s), (A i * A (i + s) + B i * B (i + s)) from
        Finset.sum_congr rfl (fun i _ => by ring)]
      exact ac
  exact ⟨0, inferInstance, rfl,
    ⟨tap, fun t => (pm t).1, by simpa using energy, lags⟩, fun t => (pm t).2⟩

/-- The `Lengths` hypothesis of `Young.Explicit.Golay` (stated verbatim:
`∀ a b, PacketAt 1 (10^a*26^b)`), proved from Turyn's construction. -/
theorem lengths : ∀ x y : ℕ, PacketAt 1 (10 ^ x * 26 ^ y) := by
  intro x y
  obtain ⟨a, b, h, hl⟩ := golay_exists 0 x y
  have hpos : 1 ≤ 10 ^ x * 26 ^ y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have := packetAt_golay h (10 ^ x * 26 ^ y - 1) (by rw [hl]; simp; omega)
  rwa [show 10 ^ x * 26 ^ y - 1 + 1 = 10 ^ x * 26 ^ y by omega] at this

/-- The hypothesis `Young.Explicit.Golay.Lengths` of the shared library. -/
theorem lengths_hyp : Young.Explicit.Golay.Lengths := lengths

/-- With it, the library's base theorem needs only its finite certificate. -/
theorem base1413_of_cert (cert : Young.Explicit.Golay.BaseCertificates) :
    Young.Explicit.Golay.Packets 1413 141 :=
  Young.Explicit.Golay.base1413 lengths_hyp cert

open Young.Explicit.Golay

theorem base1630_of_cert (cert : BaseCertificates) : Packets 1630 149 :=
  base1630 lengths_hyp cert

theorem base3918_of_cert (cert : BaseCertificates) : Packets 3918 277 :=
  base3918 lengths_hyp cert

end ReviewGolay
