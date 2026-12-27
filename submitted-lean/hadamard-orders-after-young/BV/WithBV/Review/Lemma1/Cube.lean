/- Source: claude-young-review, Review/Lemma1/Cube.lean. -/
import WithBV.Review.Lemma1.Gowers

/-!
# Gowers sums as cube sums, and from `Z/P` to `Z`

`cubeProd f n h = prod_omega C^|omega| f(n + omega.h)` is the summand of
Teravainen's integer Gowers norm. On `Z/P` the average of `cubeProd` is
the recursive `gS` (`gS_eq_cube`). For `f` supported in `[0, N)` and
`P >= (k+1) N`, the `Z/P` cube sum of `f(val u)` equals the integer cube
sum (LEMMA1.md Lemma 3.2, `cube_lift`).
-/

open Finset ComplexConjugate

namespace Review.Lemma1

/-- `|omega|`, the number of ones. -/
def wt {k : ℕ} (ω : Fin k → Bool) : ℕ := ∑ i, if ω i then 1 else 0

/-- `C^|omega|`: conjugate when `omega` has an odd number of ones. -/
def cj {k : ℕ} (ω : Fin k → Bool) (z : ℂ) : ℂ := if wt ω % 2 = 1 then conj z else z

/-- The vertex `n + omega.h`. -/
def vtx {A : Type*} [AddCommMonoid A] {k : ℕ} (n : A) (h : Fin k → A) (ω : Fin k → Bool) : A :=
  n + ∑ i, if ω i then h i else 0

/-- The cube product `prod_omega C^|omega| f(n + omega.h)`. -/
noncomputable def cubeProd {A : Type*} [AddCommMonoid A] {k : ℕ} (f : A → ℂ) (n : A)
    (h : Fin k → A) : ℂ :=
  ∏ ω : Fin k → Bool, cj ω (f (vtx n h ω))

theorem cj_mul {k : ℕ} (ω : Fin k → Bool) (a b : ℂ) : cj ω (a * b) = cj ω a * cj ω b := by
  unfold cj; split_ifs <;> simp

theorem cj_conj {k : ℕ} (ω : Fin k → Bool) (z : ℂ) : cj ω (conj z) = conj (cj ω z) := by
  unfold cj; split_ifs <;> simp

theorem wt_cons {k : ℕ} (b : Bool) (ω : Fin k → Bool) :
    wt (Fin.cons b ω : Fin (k + 1) → Bool) = (if b then 1 else 0) + wt ω := by
  unfold wt; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]

theorem cj_cons_false {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    cj (Fin.cons false ω : Fin (k + 1) → Bool) z = cj ω z := by
  unfold cj; rw [wt_cons]; simp

theorem cj_cons_true {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    cj (Fin.cons true ω : Fin (k + 1) → Bool) z = conj (cj ω z) := by
  unfold cj; rw [wt_cons]; simp only [if_true]
  split_ifs with h1 h2 h2 <;> first | omega | simp

theorem vtx_cons {A : Type*} [AddCommMonoid A] {k : ℕ} (n h0 : A) (h : Fin k → A) (b : Bool)
    (ω : Fin k → Bool) :
    vtx n (Fin.cons h0 h) (Fin.cons b ω) = vtx n h ω + (if b then h0 else 0) := by
  unfold vtx
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  abel

theorem cubeProd_cons {A : Type*} [AddCommMonoid A] {k : ℕ} (f : A → ℂ) (n h0 : A)
    (h : Fin k → A) :
    cubeProd f n (Fin.cons h0 h) = cubeProd (fun x => f x * conj (f (x + h0))) n h := by
  unfold cubeProd
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).prod_comp, Fintype.prod_prod_type,
    Fintype.prod_bool, ← prod_mul_distrib]
  refine prod_congr rfl fun ω _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, vtx_cons, cj_cons_true, cj_cons_false,
    if_true, Bool.false_eq_true, if_false, add_zero, cj_mul, cj_conj]
  ring

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- On a finite group, `gS k F` is the average of the cube products. -/
theorem gS_eq_cube : ∀ (k : ℕ) (F : G → ℂ),
    gS k F = avg fun n : G => avg fun h : Fin k → G => cubeProd F n h := by
  intro k
  induction k with
  | zero =>
    intro F
    show avg F = _
    refine avg_congr fun n => ?_
    have : Nonempty (Fin 0 → G) := ⟨Fin.elim0⟩
    rw [show (fun h : Fin 0 → G => cubeProd F n h) = fun _ => F n by
      funext h; unfold cubeProd vtx cj wt; simp]
    unfold avg
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card (Fin 0 → G) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  | succ k ih =>
    intro F
    show (avg fun h => gS k (dlt F h)) = _
    simp only [ih]
    have e : ∀ n : G, (avg fun h : Fin (k + 1) → G => cubeProd F n h) =
        avg fun h0 : G => avg fun h : Fin k → G => cubeProd (dlt F h0) n h := by
      intro n
      rw [← avg_equiv (Fin.consEquiv fun _ : Fin (k + 1) => G), avg_prod]
      refine avg_congr fun h0 => avg_congr fun h => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, cubeProd_cons]
      rfl
    simp only [e]
    rw [avg_comm]

end Review.Lemma1

namespace Review.Lemma1

theorem vtx_single {A : Type*} [AddCommMonoid A] {k : ℕ} (n : A) (h : Fin k → A) (i : Fin k) :
    vtx n h (Pi.single i true) = n + h i := by
  unfold vtx
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem vtx_zero {A : Type*} [AddCommMonoid A] {k : ℕ} (n : A) (h : Fin k → A) :
    vtx n h (fun _ => false) = n := by
  unfold vtx; simp

theorem cubeProd_eq_zero {A : Type*} [AddCommMonoid A] {k : ℕ} (f : A → ℂ) (n : A)
    (h : Fin k → A) (ω : Fin k → Bool) (h0 : f (vtx n h ω) = 0) : cubeProd f n h = 0 := by
  unfold cubeProd
  exact Finset.prod_eq_zero (mem_univ ω) (by unfold cj; split_ifs <;> simp [h0])

/-- The residue of an integer `v` in `(-k N, (k+1) N)` sees the same value of
`f` as `v`, when `f` is supported in `[0, N)` and `(k+1) N <= P`. -/
theorem val_cast_eq {P N k : ℕ} [NeZero P] (f : ℤ → ℂ) (hf : ∀ n, f n ≠ 0 → 0 ≤ n ∧ n < N)
    (hP : (k + 1) * N ≤ P) (v : ℤ) (h1 : -(k * (N : ℤ)) ≤ v) (h2 : v < (k + 1) * (N : ℤ)) :
    f (((v : ZMod P).val : ℕ) : ℤ) = f v := by
  have hv : (((v : ZMod P).val : ℕ) : ℤ) = v % (P : ℤ) := ZMod.val_intCast v
  have hP' : ((k + 1 : ℕ) : ℤ) * (N : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP
  push_cast at hP'
  rcases le_or_gt 0 v with h | h
  · rw [hv, Int.emod_eq_of_lt h (by nlinarith)]
  · have e : v % (P : ℤ) = v + P := by
      rw [← Int.add_mul_emod_self_right v 1 (P : ℤ), one_mul]
      exact Int.emod_eq_of_lt (by nlinarith) (by linarith)
    rw [hv, e]
    have a : f (v + P) = 0 := by
      by_contra hne; have := (hf _ hne).2; nlinarith
    have b : f v = 0 := by
      by_contra hne; have := (hf _ hne).1; linarith
    rw [a, b]

/-- LEMMA1.md Lemma 3.2: the `Z/P` cube sum equals the integer cube sum. -/
theorem cube_lift {P N k : ℕ} [NeZero P] (f : ℤ → ℂ) (hf : ∀ n, f n ≠ 0 → 0 ≤ n ∧ n < N)
    (hP : (k + 1) * N ≤ P) (h2N : 2 * N ≤ P) :
    (∑ n : ZMod P, ∑ h : Fin k → ZMod P, cubeProd (fun u : ZMod P => f (u.val : ℤ)) n h) =
      ∑' p : ℤ × (Fin k → ℤ), cubeProd f p.1 p.2 := by
  classical
  set S : Finset (ℤ × (Fin k → ℤ)) :=
    Finset.Ico 0 (N : ℤ) ×ˢ Fintype.piFinset fun _ => Finset.Ioo (-(N : ℤ)) N
  set red : ℤ × (Fin k → ℤ) → ZMod P × (Fin k → ZMod P) := fun p => (p.1, fun i => p.2 i)
  -- the integer sum is the sum over S
  have tz : ∀ p ∉ S, cubeProd f p.1 p.2 = 0 := by
    intro p hp
    by_cases hn : f p.1 = 0
    · exact cubeProd_eq_zero f p.1 p.2 _ (by rw [vtx_zero]; exact hn)
    · obtain ⟨n0, n1⟩ := hf _ hn
      have : ¬ ∀ i, p.2 i ∈ Finset.Ioo (-(N : ℤ)) N := by
        intro hall; apply hp
        exact mem_product.mpr ⟨mem_Ico.mpr ⟨n0, n1⟩, Fintype.mem_piFinset.mpr hall⟩
      push_neg at this
      obtain ⟨i, hi⟩ := this
      refine cubeProd_eq_zero f p.1 p.2 (Pi.single i true) ?_
      rw [vtx_single]
      by_contra hne
      obtain ⟨a, b⟩ := hf _ hne
      exact hi (mem_Ioo.mpr ⟨by linarith, by linarith⟩)
  rw [tsum_eq_sum (s := S) (fun p hp => tz p hp)]
  -- vertex bounds on S
  have vb : ∀ p ∈ S, ∀ ω : Fin k → Bool,
      -(k * (N : ℤ)) ≤ vtx p.1 p.2 ω ∧ vtx p.1 p.2 ω < (k + 1) * (N : ℤ) := by
    intro p hp ω
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    obtain ⟨n0, n1⟩ := mem_Ico.mp h1
    have hh := Fintype.mem_piFinset.mp h2
    have lo : -(k * ((N : ℤ) - 1)) ≤ ∑ i, (if ω i then p.2 i else 0) := by
      have : ∑ _i : Fin k, (-((N : ℤ) - 1)) ≤ ∑ i, (if ω i then p.2 i else 0) :=
        sum_le_sum fun i _ => by
          have := mem_Ioo.mp (hh i); split_ifs <;> omega
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this; linarith
    have hi : ∑ i, (if ω i then p.2 i else 0) ≤ k * ((N : ℤ) - 1) := by
      have : ∑ i, (if ω i then p.2 i else 0) ≤ ∑ _i : Fin k, ((N : ℤ) - 1) :=
        sum_le_sum fun i _ => by
          have := mem_Ioo.mp (hh i); split_ifs <;> omega
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this; linarith
    unfold vtx
    constructor <;> nlinarith
  -- termwise agreement
  have agree : ∀ p ∈ S, cubeProd (fun u : ZMod P => f (u.val : ℤ)) (red p).1 (red p).2 =
      cubeProd f p.1 p.2 := by
    intro p hp
    unfold cubeProd
    refine prod_congr rfl fun ω _ => ?_
    congr 1
    have : vtx (red p).1 (red p).2 ω = ((vtx p.1 p.2 ω : ℤ) : ZMod P) := by
      simp only [red, vtx]; push_cast; rfl
    rw [this]
    exact val_cast_eq f hf hP _ (vb p hp ω).1 (vb p hp ω).2
  -- injectivity of red on S
  have inj : Set.InjOn red S := by
    intro p hp q hq e
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    obtain ⟨hq1, hq2⟩ := mem_product.mp hq
    have e1 : (p.1 : ZMod P) = q.1 := congrArg Prod.fst e
    have e2 : ∀ i, (p.2 i : ZMod P) = q.2 i := fun i => congrFun (congrArg Prod.snd e) i
    have key : ∀ a b : ℤ, (a : ZMod P) = b → |a - b| < P → a = b := by
      intro a b hab hlt
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub b a P).mp hab.symm
      obtain ⟨c, hc⟩ := this
      have : c = 0 := by
        by_contra hc0
        have : (P : ℤ) ≤ |a - b| := by
          rw [show a - b = (P : ℤ) * c by linarith, abs_mul, abs_of_nonneg (by positivity)]
          have : 1 ≤ |c| := Int.one_le_abs hc0
          nlinarith
        linarith
      subst this; linarith
    have hP2 : (2 * N : ℤ) ≤ P := by exact_mod_cast h2N
    refine Prod.ext (key _ _ e1 ?_) (funext fun i => key _ _ (e2 i) ?_)
    · obtain ⟨a0, a1⟩ := mem_Ico.mp hp1; obtain ⟨b0, b1⟩ := mem_Ico.mp hq1
      rw [abs_lt]; constructor <;> linarith
    · obtain ⟨a0, a1⟩ := mem_Ioo.mp (Fintype.mem_piFinset.mp hp2 i)
      obtain ⟨b0, b1⟩ := mem_Ioo.mp (Fintype.mem_piFinset.mp hq2 i)
      rw [abs_lt]; constructor <;> linarith
  -- the Z/P sum is over the image of S
  rw [← Fintype.sum_prod_type' (f := fun n h => cubeProd (fun u : ZMod P => f (u.val : ℤ)) n h)]
  rw [← sum_subset (subset_univ (S.image red)) ?_]
  · rw [sum_image inj]
    exact sum_congr rfl agree
  · intro q _ hq
    by_contra hne
    apply hq
    have hv : ∀ ω, f (((vtx q.1 q.2 ω).val : ℕ) : ℤ) ≠ 0 := by
      intro ω h0
      exact hne (cubeProd_eq_zero _ _ _ ω h0)
    have hn := hf _ (by have := hv (fun _ => false); rwa [vtx_zero] at this)
    have hh : ∀ i, 0 ≤ (((q.1 + q.2 i).val : ℕ) : ℤ) ∧ (((q.1 + q.2 i).val : ℕ) : ℤ) < N :=
      fun i => hf _ (by have := hv (Pi.single i true); rwa [vtx_single] at this)
    refine mem_image.mpr ⟨(((q.1.val : ℕ) : ℤ), fun i => (((q.1 + q.2 i).val : ℕ) : ℤ) - q.1.val),
      mem_product.mpr ⟨mem_Ico.mpr hn, Fintype.mem_piFinset.mpr fun i => mem_Ioo.mpr
        ⟨by linarith [(hh i).1, hn.2], by linarith [(hh i).2, hn.1]⟩⟩, ?_⟩
    simp only [red]
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp
    · push_cast; simp

end Review.Lemma1
