module

public import TwoPair.Product

/-!
# Paired sums in sparse coordinates

At the identity the four coordinates are all 1. At every other site a
single coordinate is ±2. We require only a sum of two autocorrelations
to be a delta in each pair. This already forces the reversal masks of
the corresponding sign words to match within each pair.
-/

@[expose] public section

namespace TwoPair.Sparse

open Finset

abbrev Letter := Option (Fin 4 × Bool)

def vec : Letter → Fin 4 → ℤ
  | none => fun _ => 1
  | some (i,b) => fun j => if i=j then (if b then -2 else 2) else 0

def decode (q : Fin 4 → ℤ) (i : Fin 4) := (q 0 + q 1 + q 2 + q 3) / 2 - q i

private theorem sign_vec : ∀ p i, IsSign (decode (vec p) i) := by
  unfold IsSign
  decide +kernel

private theorem even_vec : ∀ (p : Letter), p ≠ none → ∀ i, 2 ∣ vec p i := by decide +kernel

private theorem dot_vec : ∀ p q, (∑ i, decode (vec p) i * decode (vec q) i) =
    ∑ i, vec p i * vec q i := by decide +kernel

private theorem match_vec : ∀ p q, (p = none ↔ q = none) → 4 ∣ vec p 0 + vec p 1 + (vec q 0 + vec q 1) →
    (decode (vec p) 0 * decode (vec q) 0 = decode (vec p) 1 * decode (vec q) 1 ∧
     decode (vec p) 2 * decode (vec q) 2 = decode (vec p) 3 * decode (vec q) 3) := by
  decide +kernel

variable {G : Type} [AddCommGroup G]

def Encoded (f : Fin 4 → G → ℤ) : Prop :=
  ∀ x, ∃ p : Letter, (p = none ↔ x = 0) ∧ (fun i => f i x) = vec p

def words (f : Fin 4 → G → ℤ) (i : Fin 4) (x : G) := decode (fun j => f j x) i

variable {f : Fin 4 → G → ℤ}

theorem Encoded.centre (hf : Encoded f) (i : Fin 4) : f i 0 = 1 := by
  obtain ⟨p,h,e⟩ := hf 0
  rw [h.mpr rfl] at e
  exact congrFun e i

theorem Encoded.even (hf : Encoded f) (i : Fin 4) {x : G} (hx : x ≠ 0) : 2 ∣ f i x := by
  obtain ⟨p,h,e⟩ := hf x
  exact (congrFun e i).symm ▸ even_vec p (mt h.mp hx) i

omit [AddCommGroup G] in
theorem words_eq (p : Letter) (x : G) (hp : (fun i => f i x) = vec p) (i : Fin 4) :
    words f i x = decode (vec p) i := by rw [words, hp]

theorem Encoded.sign (hf : Encoded f) : Signs (words f) := by
  intro i x
  obtain ⟨p,_,e⟩ := hf x
  rw [words_eq p x e]
  exact sign_vec p i

variable [Fintype G]

theorem Encoded.total (hf : Encoded f) (d : G) :
    TwoPair.total (words f) d = TwoPair.total f d := by
  unfold TwoPair.total corr
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin 4))) (t := (univ : Finset G))]
  apply Fintype.sum_congr
  intro x
  obtain ⟨p,_,e⟩ := hf x
  obtain ⟨q,_,g⟩ := hf (x+d)
  have he (i) : f i x = vec p i := congrFun e i
  have hg (i) : f i (x+d) = vec q i := congrFun g i
  simp only [words_eq p x e, words_eq q (x+d) g, he, hg, dot_vec]

/-- Every contribution except the two incident with the origin is a multiple of four. -/
theorem Encoded.residue (hf : Encoded f) (i : Fin 4) {d : G} (hd : d ≠ 0) :
    4 ∣ corr (f i) (f i) d - f i d - f i (-d) := by
  classical
  have a : f i d = ∑ x : G, if x = 0 then f i d else 0 := by simp
  have b : f i (-d) = ∑ x : G, if x = -d then f i (-d) else 0 := by simp
  rw [a, b, corr, ← sum_sub_distrib, ← sum_sub_distrib]
  apply dvd_sum
  intro x _
  by_cases hx : x = 0
  · simp [hx, hf.centre, hd]
  by_cases hy : x = -d
  · simp [hy, hf.centre, hd]
  rw [ite_eq_right hx, ite_eq_right hy, sub_zero, sub_zero]
  exact mul_dvd_mul (hf.even i hx) (hf.even i (mt eq_neg_of_add_eq_zero_left hy))

variable [DecidableEq G]

def energy (d : G) : ℤ := if d=0 then Fintype.card G else 0

structure Split (f : Fin 4 → G → ℤ) : Prop where
  enc : Encoded f
  left (d : G) : corr (f 0) (f 0) d + corr (f 1) (f 1) d = 2 * energy d
  right (d : G) : corr (f 2) (f 2) d + corr (f 3) (f 3) d = 2 * energy d

theorem Split.paired (hf : Split f) : Hyp 0 (words f) := by
  refine ⟨hf.enc.sign, ?_, ?_⟩
  · intro d hd
    change TwoPair.total (words f) d = 0
    rw [hf.enc.total, TwoPair.total, Fin.sum_univ_four, add_assoc (_+_) _ _,
      hf.left, hf.right, energy, ite_eq_right hd]
    decide
  intro i j hij x
  rw [zero_sub]
  obtain ⟨p,hp,e⟩ := hf.enc x
  obtain ⟨q,hq,g⟩ := hf.enc (-x)
  have he : 4 ∣ f 0 x + f 1 x + (f 0 (-x) + f 1 (-x)) := by
    by_cases hx : x=0
    · simp [hx,hf.enc.centre]
    have a := hf.enc.residue 0 hx
    have b := hf.enc.residue 1 hx
    have c := hf.left x
    rw [energy,ite_eq_right hx] at c
    omega
  have e₀ (k) : f k x = vec p k := congrFun e k
  have g₀ (k) : f k (-x) = vec q k := congrFun g k
  rw [e₀,e₀,g₀,g₀] at he
  obtain ⟨a,b⟩ := match_vec p q (by simp [hp,hq]) he
  simp only [words_eq p x e, words_eq q (-x) g]
  have h : i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by omega
  rcases h with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | rfl | exact a | exact a.symm | exact b | exact b.symm

/-- A stronger input. We only need amicability within a pair. -/
structure Flat (f : Fin 4 → G → ℤ) : Prop where
  enc : Encoded f
  perfect (i : Fin 4) (d : G) : corr (f i) (f i) d = energy d
  left (d : G) : corr (f 0) (f 1) d = corr (f 1) (f 0) d
  right (d : G) : corr (f 2) (f 3) d = corr (f 3) (f 2) d

theorem Flat.split (hf : Flat f) : Split f :=
  ⟨hf.enc, fun d => by rw [hf.perfect,hf.perfect,two_mul],
    fun d => by rw [hf.perfect,hf.perfect,two_mul]⟩

end TwoPair.Sparse
