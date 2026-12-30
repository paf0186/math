/- Source: claude-review-base, Young/FM/Model1.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.ClassCount
import Mathlib.Data.ZMod.QuotientRing

/-! Counting points of the region by the residues of their original
coordinates `(L, L', h, v_1, …, v_4)`: a union `Ω` of classes modulo an odd
`d` holds `#Ω · #Bx / d^7` points up to `#Ω · 100 (8Y+1)^6`, and for `d` a
product of distinct primes the classes with prescribed residues modulo each
prime are counted by the Chinese remainder theorem. -/

open Finset

namespace Young.FM
open Young.Review Count1

/-- The original coordinates `(L, L', h, v_1, …, v_4)`. -/
def orig (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) : Fin 7 → ℤ :=
  ![8 * y.1.1 + 2, 8 * y.1.2 + 2, 4 * y.2.1, 4 * y.2.2 0 + 1, 4 * y.2.2 1 + 1,
    4 * y.2.2 2 + 1, 4 * y.2.2 3 + 1]

/-- The residues of the original coordinates modulo `d`. -/
def red (d : ℕ) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) : Fin 7 → ZMod d :=
  fun j => ((orig y j : ℤ) : ZMod d)

/-- The class of the transformed coordinates matching `β`. -/
def tcls {d : ℕ} (β : Fin 7 → ZMod d) : Fin 7 → ZMod d :=
  ![(β 0 - 2) * (8 : ZMod d)⁻¹, (β 1 - 2) * (8 : ZMod d)⁻¹, (β 2 - 0) * (4 : ZMod d)⁻¹,
    (β 3 - 1) * (4 : ZMod d)⁻¹, (β 4 - 1) * (4 : ZMod d)⁻¹, (β 5 - 1) * (4 : ZMod d)⁻¹,
    (β 6 - 1) * (4 : ZMod d)⁻¹]

lemma unit_iff {d : ℕ} {u x b β : ZMod d} (hu : u * u⁻¹ = 1) :
    u * x + b = β ↔ x = (β - b) * u⁻¹ := by
  constructor
  · intro h; rw [← h]; linear_combination (-x) * hu
  · intro h; rw [h]; linear_combination (β - b) * hu

lemma inv_ok {d : ℕ} (hd : Odd d) (a k : ℕ) (ha : a = 2 ^ k) :
    ((a : ℕ) : ZMod d) * ((a : ℕ) : ZMod d)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one a (by rw [ha]; exact Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hd))

lemma red_eq_iff {d : ℕ} (hd : Odd d) (β : Fin 7 → ZMod d) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) :
    red d y = β ↔ inClass (tcls β) y := by
  have h8 : (8 : ZMod d) * (8 : ZMod d)⁻¹ = 1 := by
    have := inv_ok hd 8 3 rfl; push_cast at this; exact this
  have h4 : (4 : ZMod d) * (4 : ZMod d)⁻¹ = 1 := by
    have := inv_ok hd 4 2 rfl; push_cast at this; exact this
  have e8 : ∀ x b β : ZMod d, 8 * x + b = β ↔ x = (β - b) * (8 : ZMod d)⁻¹ :=
    fun _ _ _ => unit_iff h8
  have e4 : ∀ x b β : ZMod d, 4 * x + b = β ↔ x = (β - b) * (4 : ZMod d)⁻¹ :=
    fun _ _ _ => unit_iff h4
  have e4' : ∀ x β : ZMod d, 4 * x = β ↔ x = β * (4 : ZMod d)⁻¹ := fun x β => by
    rw [← sub_zero β, ← e4 x 0 β, add_zero, sub_zero]
  have c : ∀ j, (red d y j = β j ↔ (match j with
      | 0 => (y.1.1 : ZMod d) = tcls β 0
      | 1 => (y.1.2 : ZMod d) = tcls β 1
      | 2 => (y.2.1 : ZMod d) = tcls β 2
      | 3 => (y.2.2 0 : ZMod d) = tcls β 3
      | 4 => (y.2.2 1 : ZMod d) = tcls β 4
      | 5 => (y.2.2 2 : ZMod d) = tcls β 5
      | 6 => (y.2.2 3 : ZMod d) = tcls β 6)) := by
    intro j
    fin_cases j <;> simp only [red, orig, tcls] <;> push_cast <;> (try simp) <;>
      first | exact e8 _ _ _ | exact e4 _ _ _ | exact e4' _ _
  rw [funext_iff]
  unfold inClass
  constructor
  · intro h
    exact ⟨(c 0).mp (h 0), (c 1).mp (h 1), (c 2).mp (h 2), fun i => by
      fin_cases i
      · exact (c 3).mp (h 3)
      · exact (c 4).mp (h 4)
      · exact (c 5).mp (h 5)
      · exact (c 6).mp (h 6)⟩
  · rintro ⟨h0, h1, h2, h3⟩ j
    fin_cases j
    · exact (c 0).mpr h0
    · exact (c 1).mpr h1
    · exact (c 2).mpr h2
    · exact (c 3).mpr (h3 0)
    · exact (c 4).mpr (h3 1)
    · exact (c 5).mpr (h3 2)
    · exact (c 6).mpr (h3 3)

theorem omega_count {Y : ℝ} (hY : 0 ≤ Y) {d : ℕ} (hd : Odd d) (Ω : Finset (Fin 7 → ZMod d)) :
    |(((Bx Y).filter fun y => red d y ∈ Ω).card : ℝ) - Ω.card * ((Bx Y).card : ℝ) / d ^ 7| ≤
      Ω.card * (100 * (8 * Y + 1) ^ 6) := by
  have d0 : 0 < d := hd.pos
  have e : (((Bx Y).filter fun y => red d y ∈ Ω).card : ℝ) =
      ∑ β ∈ Ω, (((Bx Y).filter (inClass (tcls β))).card : ℝ) := by
    refine (congrArg (Nat.cast : ℕ → ℝ) (card_eq_sum_card_fiberwise (f := red d) (t := Ω)
      (fun y hy => (mem_filter.mp hy).2))).trans ?_
    push_cast
    refine sum_congr rfl fun β _ => ?_
    congr 2
    rw [filter_filter]
    refine filter_congr fun y _ => ?_
    rw [← red_eq_iff hd]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ ‹_›, h⟩
  rw [e, mul_div_assoc, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← nsmul_eq_mul,
    ← sum_const]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun β _ => class_count hY d d0 _)

/-! The Chinese remainder count. -/

section CRT
variable (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)

/-- The product of the primes of `B`, indexed by the subtype. -/
def dB : ℕ := ∏ i : B, (i : ℕ)

include hB

lemma dB_pos : 0 < dB B := prod_pos fun i _ => (hB i i.2).pos

omit hB in
lemma dB_eq : dB B = ∏ p ∈ B, p := prod_coe_sort B (fun p => p)

lemma coprime_B : Pairwise (Function.onFun Nat.Coprime fun i : B => (i : ℕ)) := by
  intro i j hij
  exact (Nat.coprime_primes (hB i i.2) (hB j j.2)).mpr (fun h => hij (Subtype.ext h))

/-- The classes modulo `dB` reducing into `Bad p` modulo each `p ∈ B`. -/
noncomputable def OmegaB (Bad : (p : ℕ) → Finset (Fin 7 → ZMod p)) :
    Finset (Fin 7 → ZMod (dB B)) :=
  haveI : NeZero (dB B) := ⟨(dB_pos B hB).ne'⟩
  univ.filter fun β => ∀ i : B,
    (fun j => ZMod.castHom (dvd_prod_of_mem (fun i : B => (i : ℕ)) (mem_univ i)) (ZMod i) (β j)) ∈
      Bad i

theorem card_OmegaB (Bad : (p : ℕ) → Finset (Fin 7 → ZMod p)) :
    (OmegaB B hB Bad).card = ∏ p ∈ B, (Bad p).card := by
  have : NeZero (dB B) := ⟨(dB_pos B hB).ne'⟩
  have : ∀ i : B, NeZero (i : ℕ) := fun i => ⟨(hB i i.2).ne_zero⟩
  set E := ZMod.prodEquivPi (fun i : B => (i : ℕ)) (coprime_B B hB)
  let F : (Fin 7 → ZMod (dB B)) ≃ ((i : B) → Fin 7 → ZMod i) :=
    (Equiv.arrowCongr (Equiv.refl _) E.toEquiv).trans (Equiv.piComm _)
  have hF : ∀ β i j, F β i j =
      ZMod.castHom (dvd_prod_of_mem (fun i : B => (i : ℕ)) (mem_univ i)) (ZMod i) (β j) := by
    intro β i j
    show E (β j) i = _
    exact ZMod.prodEquivPi_apply _ _ _ _
  rw [← prod_coe_sort B (fun p => (Bad p).card), ← Fintype.card_piFinset (fun i : B => Bad i)]
  refine card_nbij' (fun β => F β) (fun f => F.symm f) ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [OmegaB, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe,
      mem_filter] at hβ
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    have : F β i = fun j => ZMod.castHom (dvd_prod_of_mem (fun i : B => (i : ℕ)) (mem_univ i))
        (ZMod i) (β j) := funext (hF β i)
    show F β i ∈ _
    rw [this]; exact hβ i
  · intro f hf
    rw [mem_coe, Fintype.mem_piFinset] at hf
    simp only [OmegaB, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe, mem_filter]
    intro i
    have e : (fun j => ZMod.castHom (dvd_prod_of_mem (fun i : B => (i : ℕ)) (mem_univ i))
        (ZMod i) (F.symm f j)) = f i := by
      funext j
      rw [← hF]; simp
    rw [e]; exact hf i
  · intro β _; simp
  · intro f _; simp

/-- A point lies in `OmegaB` exactly when its residues modulo each `p ∈ B`
lie in `Bad p`. -/
lemma red_mem_OmegaB (Bad : (p : ℕ) → Finset (Fin 7 → ZMod p)) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) :
    red (dB B) y ∈ OmegaB B hB Bad ↔ ∀ p ∈ B, red p y ∈ Bad p := by
  haveI : NeZero (dB B) := ⟨(dB_pos B hB).ne'⟩
  simp only [OmegaB, mem_filter, mem_univ, true_and]
  have e : ∀ i : B, (fun j => ZMod.castHom (dvd_prod_of_mem (fun i : B => (i : ℕ)) (mem_univ i))
      (ZMod i) (red (dB B) y j)) = red i y := by
    intro i; funext j; exact map_intCast _ _
  simp only [e]
  exact ⟨fun h p hp => h ⟨p, hp⟩, fun h i => h i i.2⟩

end CRT

end Young.FM
