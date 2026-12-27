import Young.Variance
import Mathlib.Tactic.NormNum

open Finset
namespace Young.Explicit

def E : ℕ → ℕ
  | 0 => 10^12
  | i+1 => 2^(E i)

theorem E_pos (i : ℕ) : 0 < E i := by
  cases i <;> rw [E] <;> positivity

abbrev Idx := ℕ × ℕ
def grid := range 4 ×ˢ range 6
noncomputable def edge (x : ℝ) (i : ℕ) := x * (29/100:ℝ)^i
noncomputable def scale (x : ℝ) (z : Idx) := edge x z.1 / 2^z.2

theorem scale_bounds {x : ℝ} (hx : 0 < x) {z : Idx} (hz : z ∈ grid) :
    x/2000 ≤ scale x z ∧ scale x z ≤ x := by
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  have i := mem_range.mp hi
  have j := mem_range.mp hj
  have lt := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 29/100)
    (by norm_num) (show z.1 ≤ 3 by omega)
  have gt := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 29/100) (by norm_num) (n := z.1)
  have a := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show z.2 ≤ 5 by omega)
  have b := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := z.2)
  unfold scale edge
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hx,mul_le_mul_of_nonneg_left lt hx.le,mul_le_mul_of_nonneg_left a hx.le]
  · rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (gt.trans b) hx.le

private theorem sep {x : ℝ} (hx : 0 < x) {i j : ℕ} (h : i < j) :
    edge x j < 5*edge x i/17 := by
  have le := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 29/100)
    (by norm_num) (show i+1 ≤ j from h)
  unfold edge
  rw [pow_succ] at le
  linarith only [mul_le_mul_of_nonneg_left le hx.le,
    show 0 < x*(29/100:ℝ)^i by positivity]

private theorem odd_unique {a b m n : ℕ} (ho : Odd m)
    (eq : 2^a*m = 2^b*n) : b ≤ a := by
  by_contra! h
  apply ho.not_two_dvd_nat
  apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^a)
  rw [eq, ← pow_succ]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ h) _

def boost (j m : ℕ) := 2^j * (64*m)

theorem band {x : ℝ} {z : Idx} {m : ℕ} (h : Good (scale x z) m) :
    5*edge x z.1/17 ≤ (boost z.2 m : ℝ) ∧ (boost z.2 m : ℝ) ≤ edge x z.1 := by
  obtain ⟨_,_,lo,hi⟩ := h
  unfold scale at lo hi
  unfold boost
  push_cast
  rw [le_div_iff₀ (by positivity)] at hi
  rw [← mul_div_assoc, div_right_comm, div_le_iff₀ (by positivity)] at lo
  constructor <;> linarith

theorem separate {x : ℝ} (hx : 0 < x) {z w : Idx} {m n : ℕ}
    (hm : Good (scale x z) m) (hn : Good (scale x w) n)
    (eq : boost z.2 m = boost w.2 n) : z = w := by
  have bm := band hm
  have bn := band hn
  rw [eq] at bm
  have eq' : 2^z.2*m = 2^w.2*n := by
    unfold boost at eq
    rw [mul_left_comm, mul_left_comm (2^w.2)] at eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64) eq
  refine Prod.ext ?_ (le_antisymm (odd_unique hn.1 eq'.symm) (odd_unique hm.1 eq'))
  rcases lt_trichotomy z.1 w.1 with h|h|h
  · linarith [sep hx h]
  · exact h
  · linarith [sep hx h]

theorem numerical (x : ℝ) (hx : 0 < x) :
    x/3264000000 < 34/10^11*x ∧ 34/10^11*x < ∑ z ∈ grid, rate * scale x z := by
  unfold grid scale edge rate mainTerm
  rw [sum_product]
  norm_num [sum_range_succ]
  constructor <;> linarith

theorem grid_count {x r : ℝ} (hx : 0 < x)
    (supply : ∀ z ∈ grid, ∃ R : Finset ℕ, r * scale x z ≤ R.card ∧
      ∀ m ∈ R, Good (scale x z) m) :
    ∑ z ∈ grid, r * scale x z ≤ (orders ⌊x⌋₊).card := by
  classical
  choose! R size good using supply
  let T (z : Idx) := (R z).image (boost z.2)
  have sub : grid.biUnion T ⊆ orders ⌊x⌋₊ := by
    intro v hv
    obtain ⟨z,hz,mem⟩ := mem_biUnion.mp hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp mem
    have h := good z hz m hm
    have pos := h.1.pos
    have le : edge x z.1 ≤ x := mul_le_of_le_one_right hx.le
      (pow_le_one₀ (by norm_num) (by norm_num))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨show 0 < boost z.2 m by unfold boost; positivity,
      Nat.le_floor ((band h).2.trans le)⟩, (sylvester z.2).mul h.2.1⟩
  have dis : (↑grid : Set Idx).PairwiseDisjoint T := by
    intro z hz w hw he
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    obtain ⟨n,hn,eq⟩ := mem_image.mp hv'
    exact he (separate hx (good z hz m hm) (good w hw n hn) eq.symm)
  have card := card_le_card sub
  rw [card_biUnion dis] at card
  apply le_trans _ (Nat.cast_le.mpr card)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro z hz
  have inj : Function.Injective (boost z.2) := by
    intro m n he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64)
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^z.2) he)
  simpa [T, card_image_of_injective _ inj] using size z hz

theorem finite_cutoff {x : ℝ} (hx : 0 < x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → Evidence y) :
    34/10^11*x < (orders ⌊x⌋₊).card := by
  classical
  have supply (z : Idx) (hz : z ∈ grid) := support
    (le_trans (by positivity : 0 ≤ x/2000) (scale_bounds hx hz).1)
    (est _ (scale_bounds hx hz).1 (scale_bounds hx hz).2)
  exact (numerical x hx).2.trans_le (grid_count hx supply)

theorem cutoff_pos (x : ℝ) (hx : 0 < x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → Evidence y) :
    x/3264000000 < (orders ⌊x⌋₊).card :=
  (numerical x hx).1.trans (finite_cutoff hx est)

theorem cutoff (x : ℝ) (hx : (E 8 : ℝ) ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → Evidence y) :
    x/3264000000 < (orders ⌊x⌋₊).card := by
  have pos : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr (E_pos 8)) hx
  exact cutoff_pos x pos est
end Young.Explicit
