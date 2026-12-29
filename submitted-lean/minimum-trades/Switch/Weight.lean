module

public import Switch.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
abbrev MatC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

def U (x : ℂ) := x * conj x = 1

theorem U.ne (a : U x) : x ≠ 0 := fun e => by simp [U,e] at a
theorem U.bar (a : U x) : U (conj x) := by unfold U; rw [starRingEnd_self_apply,mul_comm]; exact a
theorem U.mul (a : U x) (b : U y) : U (x*y) := by
  unfold U at *
  rw [map_mul,mul_mul_mul_comm,a,b,mul_one]
theorem U.sq (a : U x) : normSq x = 1 := by
  unfold U at a
  rw [mul_conj] at a
  exact ofReal_injective (by simpa using a)
theorem U.cancel (a : U x) : conj x * x = 1 := (mul_comm _ _).trans a

noncomputable def gram (H : MatC n) (i j : Fin n) (s : Finset (Fin n)) :=
  ∑ p ∈ s, H i p * conj (H j p)

structure W (H : MatC n) (w : ℕ) : Prop where
  pos : 0 < w
  entry : ∀ i p, H i p = 0 ∨ U (H i p)
  orth : ∀ i j, gram H i j univ = if i = j then (w : ℂ) else 0

theorem reverse_gram (h : W H w) : Hᴴ * H = (w : ℂ) • (1 : MatC n) := by
  have e : H * Hᴴ = (w : ℂ) • (1 : MatC n) := by
    ext i j
    simpa [gram,Matrix.mul_apply,Matrix.one_apply,mul_ite] using h.orth i j
  have nz : (w : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have b : H * ((w : ℂ)⁻¹ • Hᴴ) = 1 := by rw [Matrix.mul_smul,e,inv_smul_smul₀ nz]
  have c := mul_eq_one_comm.mp b
  rw [smul_mul_assoc] at c
  exact (inv_smul_eq_iff₀ nz).mp c

theorem W.tr (h : W H w) : W Hᵀ w := by
  refine ⟨h.pos,fun i p => h.entry p i,fun i j => ?_⟩
  have e := congrArg (fun M : MatC n => M j i) (reverse_gram h)
  simpa [gram,Matrix.mul_apply,Matrix.one_apply,mul_ite,mul_comm,eq_comm] using e

noncomputable section
open scoped Classical
def changes (H Y : MatC n) (i : Fin n) := univ.filter fun p => H i p ≠ Y i p
def active (H Y : MatC n) := univ.filter fun i => (changes H Y i).Nonempty
def distance (H Y : MatC n) := ∑ i, (changes H Y i).card
def delta (H Y : MatC n) (i p : Fin n) := H i p - Y i p

@[simp] theorem change : p ∈ changes H Y i ↔ H i p ≠ Y i p := by simp [changes]
@[simp] theorem act : i ∈ active H Y ↔ (changes H Y i).Nonempty := by simp [active]
theorem moved (a : p ∈ changes H Y i) : i ∈ active H Y := act.mpr ⟨p,a⟩
theorem delta_ne (a : p ∈ changes H Y i) : delta H Y i p ≠ 0 := sub_ne_zero.mpr (change.mp a)
theorem change_swap (H Y : MatC n) (i) : changes Y H i = changes H Y i := by
  ext; simp [ne_comm]
theorem act_swap (H Y : MatC n) : active Y H = active H Y := by
  ext; simp [change_swap H Y]
theorem distance_swap (H Y : MatC n) : distance Y H = distance H Y := by
  simp [distance,change_swap H Y]
theorem distance_tr (H Y : MatC n) : distance Hᵀ Yᵀ = distance H Y := by
  have count (A B : MatC n) :
      distance A B = ∑ i, ∑ j, if A i j ≠ B i j then (1 : ℕ) else 0 := by
    unfold distance changes
    apply sum_congr rfl
    intro i _
    exact (by simpa only [Nat.cast_id] using
      (sum_boole (R := ℕ) (fun j => A i j ≠ B i j) univ).symm)
  rw [count, count, sum_comm]
  rfl

theorem same (hj : j ∉ active H Y) (p) : H j p = Y j p := by
  by_contra bad
  exact hj (moved (change.mpr bad))

theorem project (h : W H w) (v : Fin n → ℂ) (p) :
    ∑ j, (∑ q, v q * conj (H j q)) * H j p = w * v p := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have inner (q) : (∑ j, v q * conj (H j q) * H j p) =
      v q * (if p = q then (w:ℂ) else 0) := by
    rw [← h.tr.orth p q,gram,mul_sum]
    exact sum_congr rfl (fun j _ => by simp only [transpose_apply]; ring)
  simp_rw [inner]
  simp [mul_ite,mul_comm]

theorem off (h : W H w) (g : W Y w) (i) (hj : j ∉ active H Y) :
    ∑ q, delta H Y i q * conj (H j q) = 0 := by
  simp only [delta,sub_mul,sum_sub_distrib]
  change gram H i j univ - _ = _
  rw [h.orth]
  simp_rw [same hj]
  exact sub_eq_zero.mpr (g.orth i j).symm

theorem restricted_project (h : W H w) (g : W Y w) (i p) :
    ∑ e ∈ active H Y ×ˢ changes H Y i,
      delta H Y i e.2 * conj (H e.1 e.2) * H e.1 p = w * delta H Y i p := by
  rw [← project h (delta H Y i),sum_product]
  refine Eq.trans ?_ (sum_subset (subset_univ _) (fun j _ hj => by rw [off h g i hj,zero_mul]))
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_subset (subset_univ _)
  intro q _ hq
  simp [delta,not_ne_iff.mp (mt change.mpr hq)]
end

end Switch.Weighing
