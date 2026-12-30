import RowProducts.Structure
import Identification.Walsh

open Finset Identification Matrix
namespace RowProducts

theorem walsh_coeff {a b : ℕ} (x y z k : Labels a b) :
    coeff (walsh a b) x y z k = if x+y+z = k then 1 else 0 :=
  coeff_of_triple_row (walsh_hadamard a b) x y z _ (walsh_triple x y z) k

theorem walsh_support {a b : ℕ} (x y z : Labels a b) :
    supportOf (coeff (walsh a b) x y z) = {x+y+z} := by
  ext k
  simp [supportOf, walsh_coeff, eq_comm]

theorem walsh_tensor_support {a b : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix J J ℚ) (x y z : Labels a b × J) :
    (supportOf (coeff (fun i j => walsh a b i.1 j.1 * B i.2 j.2) x y z)).card ≤
      Fintype.card J := by
  let T := ({x.1+y.1+z.1} : Finset (Labels a b)) ×ˢ (univ : Finset J)
  have sub : supportOf (coeff (fun i j => walsh a b i.1 j.1 * B i.2 j.2) x y z) ⊆ T := by
    intro k hk
    have hn := (mem_filter.mp hk).2
    rw [coeff_tensor, walsh_coeff] at hn
    by_cases e : x.1+y.1+z.1 = k.1
    · simp [T, e]
    · simp [e] at hn
  simpa [T] using card_le_card sub

variable {I : Type*} [Fintype I] [DecidableEq I]

def SupportBound (H : Matrix I I ℚ) (s : ℕ) : Prop :=
  ∀ i a b, (supportOf (coeff H i a b)).card ≤ s

theorem support_with_repeats {s : ℕ} (hs : 1 ≤ s)
    {H : Matrix I I ℚ} (hh : ButsonTowers.IsHadamard H)
    (h : ∀ i a b, i ≠ a → i ≠ b → a ≠ b → (supportOf (coeff H i a b)).card ≤ s) :
    SupportBound H s := by
  have same (i b : I) : (supportOf (coeff H i i b)).card ≤ s := by
    have he : supportOf (coeff H i i b) = {b} := by
      ext k
      simp [supportOf, coeff_repeated hh, eq_comm]
    simpa [he] using hs
  intro i a b
  by_cases hi : i = a
  · subst a; exact same _ _
  by_cases hj : i = b
  · subst b
    rw [show coeff H i a i = coeff H i i a from funext (coeff_swap_second H i a i)]
    exact same _ _
  by_cases hk : a = b
  · subst b
    rw [show coeff H i a a = coeff H a a i from
      funext fun k => (coeff_swap_first H i a a k).trans (coeff_swap_second H a i a k)]
    exact same _ _
  exact h i a b hi hj hk

/-- Each changed row uses one field column of a closed set of four.
Every row in that set uses the same set and the same column. -/
structure Round (H : Matrix I I ℚ) where
  block : I → Finset I
  field : I → I
  size : ∀ i, block i = ∅ ∨ (block i).card = 4
  self : ∀ i, block i ≠ ∅ → i ∈ block i
  agree : ∀ i, ∀ j ∈ block i, block j = block i ∧ field j = field i
  closed : ∀ i j, ∏ k ∈ block i, H k (field i) = ∏ k ∈ block i, H k j

namespace Round
variable {H : Matrix I I ℚ} (R : Round H)

def mixing : Matrix I I ℚ := fun i k =>
  (if i = k then 1 else 0) -
    if k ∈ R.block i then H i (R.field i) * H k (R.field i) / 2 else 0

omit [Fintype I] [DecidableEq I] in
theorem mem_symm (i k : I) : k ∈ R.block i ↔ i ∈ R.block k := by
  have aux (p q : I) (hq : q ∈ R.block p) : p ∈ R.block q := by
    rw [(R.agree p q hq).1]
    exact R.self p (ne_empty_iff_nonempty.mpr ⟨_,hq⟩)
  exact ⟨aux i k, aux k i⟩

theorem symm (i k : I) : R.mixing i k = R.mixing k i := by
  unfold mixing
  simp only [eq_comm (a := i) (b := k), ← R.mem_symm i k]
  by_cases h : k ∈ R.block i
  · simp [h, (R.agree i k h).2, mul_comm]
  · simp [h]

theorem sparse (i : I) : (supportOf (R.mixing i)).card ≤ 4 := by
  rcases R.size i with he | he
  · have sub : supportOf (R.mixing i) ⊆ {i} := by
      intro k hk
      by_contra hn
      have hki : i ≠ k := fun h => hn (by simp [h])
      exact (mem_filter.mp hk).2 (by simp [mixing, he, hki])
    exact (card_le_card sub).trans (by simp)
  · have hi : i ∈ R.block i := R.self i (by intro hem; simp [hem] at he)
    have sub : supportOf (R.mixing i) ⊆ R.block i := by
      intro k hk
      by_contra hn
      have hki : i ≠ k := fun h => hn (h ▸ hi)
      exact (mem_filter.mp hk).2 (by simp [mixing, hn, hki])
    exact (card_le_card sub).trans he.le

theorem sparse_col (i : I) : (supportOf fun j => R.mixing j i).card ≤ 4 := by
  rw [show (fun j => R.mixing j i) = R.mixing i from funext fun j => R.symm j i]
  exact R.sparse i

theorem mul_apply (B : Matrix I I ℚ) (i j : I) :
    (R.mixing * B) i j =
      B i j - H i (R.field i) * (∑ k ∈ R.block i, H k (R.field i) * B k j) / 2 := by
  simp only [Matrix.mul_apply, mixing, sub_mul, sum_sub_distrib, ite_mul,
    one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum, sum_div]
  simp only [mem_univ, filter_eq, ite_eq_left, sum_singleton]
  congr 1
  apply sum_congr rfl
  intro k _
  ring


theorem orthogonal (h : ButsonTowers.IsHadamard H) :
    R.mixing * R.mixing.transpose = 1 := by
  have ht : R.mixing.transpose = R.mixing := by ext i k; exact R.symm k i
  rw [ht]
  ext i j
  rw [R.mul_apply]
  have he (k : I) (hk : k ∈ R.block i) :
      H k (R.field i) * R.mixing k j =
        (if j = k then H j (R.field i) else 0) -
          (if j ∈ R.block i then H j (R.field i) / 2 else 0) := by
    obtain ⟨hb,hf⟩ := R.agree i k hk
    simp only [mixing, hb, hf, mul_sub, mul_ite, mul_one, mul_zero, eq_comm (a := k) (b := j)]
    congr 1
    · split <;> simp_all only
    · split
      · linear_combination (H j (R.field i) / 2) * sign_sq h k (R.field i)
      · rfl
  rw [sum_congr rfl he, sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
  simp only [mixing, Matrix.one_apply]
  by_cases hj : j ∈ R.block i
  · have hc := (R.size i).resolve_left (ne_empty_iff_nonempty.mpr ⟨_, hj⟩)
    simp only [hj, ite_true, hc, Nat.cast_ofNat]
    ring
  · simp [hj]

theorem applied_sign (h : ButsonTowers.IsHadamard H) :
    ButsonTowers.IsSignMatrix (R.mixing * H) := by
  intro i j
  rw [R.mul_apply]
  rcases R.size i with he | he
  · simpa [he] using h.2.1 i j
  have hi := R.self i (by intro e; simp [e] at he)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (R.block i) = 4 by simpa using he)).symm
  let u (k : Fin 4) := H (e k) (R.field i)
  let v (k : Fin 4) := H (e k) j
  have hprod (l : I) : ∏ k : Fin 4, H (e k) l = ∏ k ∈ R.block i, H k l := by
    rw [Equiv.prod_comp e (fun k => H k.val l)]
    exact prod_attach (R.block i) (fun k => H k l)
  have hp : ∏ k, u k = ∏ k, v k := by
    unfold u v
    rw [hprod, hprod, R.closed i j]
  have hs : ∑ k, u k * v k = ∑ k ∈ R.block i, H k (R.field i) * H k j := by
    unfold u v
    rw [Equiv.sum_comp e (fun k => H k.val (R.field i) * H k.val j)]
    exact sum_attach (R.block i) (fun k => H k (R.field i) * H k j)
  obtain ⟨x,hx⟩ := e.surjective ⟨i,hi⟩
  have hv : v x = H i j := by simp [v,hx]
  have hu : u x = H i (R.field i) := by simp [u,hx]
  have hr := reflect_closed_column u v (fun k => h.2.1 _ _) (fun k => h.2.1 _ _) hp x
  rw [hv,hu,hs] at hr
  rw [hr]
  split
  · rcases h.2.1 i j with hh | hh <;> simp [hh]
  · exact h.2.1 _ _

theorem hadamard (h : ButsonTowers.IsHadamard H) :
    ButsonTowers.IsHadamard (R.mixing * H) := by
  refine ⟨h.1, R.applied_sign h, ?_⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H, h.2.2,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, R.orthogonal h]

theorem step {s : ℕ} (hs : SupportBound H s) :
    SupportBound (R.mixing * H) (256*s) :=
  mixed_support_bound R.mixing H 4 s R.sparse R.sparse_col hs

end Round

/-- Each new matrix is obtained by one round on the preceding matrix. -/
def SwitchSequence (A : ℕ → Matrix I I ℚ) (d : ℕ) : Prop :=
  ∀ t < d, ∃ R : Round (A t), A (t+1) = R.mixing * A t

theorem switched_support (A : ℕ → Matrix I I ℚ) (s d : ℕ)
    (hH : ButsonTowers.IsHadamard (A 0)) (hs : SupportBound (A 0) s)
    (hA : SwitchSequence A d) :
    ButsonTowers.IsHadamard (A d) ∧
    SupportBound (A d) (min (Fintype.card I) (256^d * s)) := by
  induction d with
  | zero =>
    refine ⟨hH, fun i a b => le_min (card_le_univ _) ?_⟩
    simpa using hs i a b
  | succ d ih =>
    obtain ⟨hh, hb⟩ := ih (fun t ht => hA t (by omega))
    obtain ⟨R, e⟩ := hA d (by omega)
    rw [e]
    refine ⟨R.hadamard hh, fun i a b => le_min (card_le_univ _) ?_⟩
    apply (R.step hb i a b).trans
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (min_le_right _ _)

end RowProducts
