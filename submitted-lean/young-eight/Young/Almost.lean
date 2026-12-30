import Young.FiniteInput
import Young.Density64

open Finset Filter
namespace Young.Almost
open scoped Classical

noncomputable def missing (x : ℕ) :=
  (Icc x (2*x)).filter fun m => Odd m ∧ ¬ H (64*m)

noncomputable def exceptions (x k p : ℕ) :=
  (Icc 1 (2*x)).filter fun n => Odd n ∧ x ≤ p*n ∧ p*n ≤ 2*x ∧
    ¬ ∃ b, R (8*n) b ∧ ¬16 ∣ b ∧ b*2^k ≤ 8*p

theorem badPairs {x k p : ℕ} (w : WidthsThrough (8*x) k)
    (pr : p.Prime) (odd : Odd p) (px : p ≤ x) (res : 2*2^k ∣ p-1) :
    ((missing x).filter (p ∣ ·)).card ≤ (exceptions x k p).card := by
  apply le_trans _ (card_image_le (s := exceptions x k p) (f := (p * ·)))
  apply card_le_card
  intro m hm
  obtain ⟨h, n, rfl⟩ := mem_filter.mp hm
  obtain ⟨int, om, bad⟩ := mem_filter.mp h
  obtain ⟨lo,hi⟩ := mem_Icc.mp int
  have on : Odd n := (Nat.odd_mul.mp om).2
  have np := on.pos
  have le := Nat.le_mul_of_pos_left n pr.pos
  refine mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨np, by omega⟩,on,lo,hi,?_⟩,rfl⟩
  rintro ⟨b,hb,val,fit⟩
  have pp := pr.two_le
  have hh := eightPrime pr odd (w.hadamard (v := p-1) (by omega) (by omega) res)
  obtain ⟨j,hj,wd⟩ := w (4*n) (by omega) (by omega)
  rw [show 2*(4*n) = 8*n by ring] at wd
  exact bad (order64 hb wd (gcd_width val)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans fit) hh)

theorem transfer {x : ℕ} {P T : Finset ℕ} {ε : ℝ}
    (sub : T ⊆ Icc 1 (2*x)) (pr : ∀ p ∈ P, p.Prime) (size : P.card ≤ x)
    (ep : 0 < ε) (large : 8 ≤ ε*recip P)
    (pairs : ∑ m ∈ T, hits P m ≤ ε/4*x*recip P) :
    (T.card : ℝ) ≤ ε*x := by
  have sp : 0 < recip P := pos_of_mul_pos_right (by linarith : 0 < ε*recip P) ep.le
  have v := (sum_le_sum_of_subset_of_nonneg sub (fun m _ _ => sq_nonneg (hits P m - recip P))).trans
    (divisorVariance (2*x) pr)
  push_cast at v
  have lower : ∑ _ ∈ T, recip P ^ 2 ≤
      ∑ m ∈ T, (2*recip P * hits P m + (hits P m - recip P)^2) :=
    sum_le_sum fun m _ => by nlinarith [sq_nonneg (hits P m)]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at lower
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos sp)
  have sc : (P.card:ℝ) ≤ x := by exact_mod_cast size
  linarith only [lower,v,mul_le_mul_of_nonneg_left pairs (by positivity : 0 ≤ 2*recip P),
    mul_le_mul_of_nonneg_left sc sp.le, mul_le_mul_of_nonneg_right large
      (by positivity : 0 ≤ (x:ℝ)*recip P)]

def Estimates (ε : ℝ) (x : ℕ) : Prop :=
  ∃ (k : ℕ) (P : Finset ℕ), WidthsThrough (8*x) k ∧ 8 ≤ ε*recip P ∧
    ∀ p ∈ P, p.Prime ∧ Odd p ∧ p ≤ x ∧ 2*2^k ∣ p-1 ∧
      ((exceptions x k p).card : ℝ) ≤ ε/4*x*(1/(p:ℝ))

theorem finite {ε : ℝ} {x : ℕ} (ep : 0 < ε) (est : Estimates ε x) :
    ((missing x).card : ℝ) ≤ ε*x := by
  obtain ⟨k,P,w,large,h⟩ := est
  have sub : P ⊆ Icc 1 x := fun p hp => mem_Icc.mpr ⟨(h p hp).1.pos,(h p hp).2.2.1⟩
  have size := card_le_card sub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at size
  apply transfer (P := P) _ (fun p hp => (h p hp).1) size ep large
  · unfold hits recip
    rw [sum_comm,mul_sum]
    simp_rw [sum_boole]
    apply sum_le_sum
    intro p hp
    obtain ⟨pr,odd,px,res,bound⟩ := h p hp
    exact le_trans (by exact_mod_cast badPairs w pr odd px res) bound
  · intro m hm
    obtain ⟨hi,odd,_⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨odd.pos,(mem_Icc.mp hi).2⟩

theorem almost_all (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, Estimates ε x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((missing x).card : ℝ) ≤ ε*x :=
  fun ε ep => (h ε ep).mono fun _ e => finite ep e

theorem density_of_estimates (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, Estimates ε x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (1/64 - ε)*x ≤ (orders x).card :=
  density64 (almost_all h)

end Young.Almost
