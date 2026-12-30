import Young.Smaller
import Mathlib.Analysis.Fourier.AddCircle

open AddCircle MeasureTheory Finset Real
namespace Young.Explicit

abbrev CircleOne := AddCircle (1:ℝ)

noncomputable def exponentialSum (S : Finset (List ℕ)) (w : List ℕ → ℂ) (x : CircleOne) :=
  ∑ l ∈ S, w l * AddCircle.fourier (l.prod : ℤ) x

theorem fourier_support (S : Finset (List ℕ)) (w : List ℕ → ℂ) (k : ℕ) (d : ℤ)
    (nonzero : (∫ x : CircleOne, exponentialSum S w x ^ k * AddCircle.fourier d x ∂haarAddCircle) ≠ 0) :
    ∃ L : List (List ℕ), L.length = k ∧ ((L.map List.prod).sum:ℕ) + d = (0:ℤ) ∧
      ∀ l ∈ L, l ∈ S := by
  induction k generalizing d with
  | zero =>
    have hd : d = 0 := by
      by_contra ne
      simp only [pow_zero,one_mul] at nonzero
      exact nonzero (integral_eq_zero_of_add_right_eq_neg
        (AddCircle.fourier_add_half_inv_index ne (by norm_num : (0:ℝ) < 1)))
    exact ⟨[],by simp [hd]⟩
  | succ k ih =>
    have cf : Continuous (exponentialSum S w) := by
      unfold exponentialSum
      exact continuous_finsetSum _ fun l _ => continuous_const.mul (AddCircle.fourier _).continuous
    have expn (x : CircleOne) :
        exponentialSum S w x ^ (k+1) * AddCircle.fourier d x =
          ∑ l ∈ S, w l * (exponentialSum S w x ^ k * AddCircle.fourier ((l.prod:ℤ)+d) x) := by
      rw [pow_succ,show exponentialSum S w x ^ k * exponentialSum S w x =
        exponentialSum S w x ^ k * ∑ l ∈ S, w l * AddCircle.fourier (l.prod:ℤ) x from rfl,
        mul_sum,sum_mul]
      apply sum_congr rfl
      intro l _
      rw [AddCircle.fourier_add]
      ring
    simp_rw [expn] at nonzero
    rw [integral_finsetSum] at nonzero
    · obtain ⟨l,hl,hne⟩ := exists_ne_zero_of_sum_ne_zero nonzero
      rw [integral_const_mul] at hne
      obtain ⟨L,len,eq,mem⟩ := ih _ (right_ne_zero_of_mul hne)
      refine ⟨l::L,by simp [len],?_,by simpa only [List.forall_mem_cons] using And.intro hl mem⟩
      simp only [List.map_cons,List.sum_cons,Nat.cast_add]
      linarith
    · intro l _
      exact (continuous_const.mul ((cf.pow k).mul (AddCircle.fourier _).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

def FourierPower (count : ℕ) : Prop :=
  ∀ j n : ℕ, 0 < n → bits j < n.log2+1 → n.log2+1 ≤ bits (j+1) →
    ∃ (k : ℕ) (t r : ℝ) (S : Finset (List ℕ)) (w : List ℕ → ℂ),
      (((n.log2+1:ℕ):ℝ)-3)/2 < t ∧ 2*t < ((n.log2+1:ℕ):ℝ) ∧
      64*Real.logb 2 t ≤ r ∧ (k:ℝ)*r ≤ t ∧
      (∀ l ∈ S, l.length = 2*k+2 ∧ l.prod ≤ n ∧ ∀ a ∈ l, 0 < a ∧ a < 2^(bits j)) ∧
      0 < (∫ x : CircleOne, exponentialSum S w x ^ count * AddCircle.fourier (-(n:ℤ)) x ∂haarAddCircle).re

theorem products_of_fourier {count : ℕ} (input : FourierPower count) : Products count := by
  intro j n hn lo hi
  obtain ⟨k,t,r,S,w,ht,ht',hr,hk,ok,pos⟩ := input j n hn lo hi
  obtain ⟨L,len,eq,mem⟩ := fourier_support S w count (-(n:ℤ)) (by
    intro hz
    rw [hz,Complex.zero_re] at pos
    exact lt_irrefl _ pos)
  exact ⟨k,t,r,L,ht,ht',hr,hk,len,by omega,fun l h => ok l (mem l h)⟩

abbrev FourierInput := FourierPower 6

theorem six_of_fourier (input : FourierInput) : SixProducts := products_of_fourier input

theorem cutoff_of_fourier (input : FourierInput) (x : ℝ) (hx : tower 800000 ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card :=
  smallerCutoff (six_of_fourier input) x hx est

end Young.Explicit
