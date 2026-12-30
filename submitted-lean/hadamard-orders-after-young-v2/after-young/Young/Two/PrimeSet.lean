/- Source: claude-six-products and codex-young-two, Young/Two/PrimeSet.lean. -/
import Young.Two.PrimeWeight
import Young.Two.Dyadic
import Young.Two.WindowProof

/-! Select the common set of primes for every position at Level 1. -/

open Real Finset
open Young.Filler (t X N FullF)

namespace Young.Window

set_option exponentiation.threshold 2000

/-- The only prime input needed for the first level. -/
def PrimeSupply : Prop :=
  ∀ x : ℝ, 2 ^ 17 < x → x ≤ 2 ^ 21 →
    ∃ A B : ℝ, 2 ^ index x ≤ A ∧ B ≤ 2 * 2 ^ index x ∧
      scale x - scale x / (2 * slots x) ≤ A ∧ B ≤ scale x ∧
      B - A = scale x / (4 * slots x) ∧
      36 * ((2 : ℝ) ^ index x / (202 * x)) ≤ (primes A B).card

theorem supply_of_theta (h4 : ThetaFour) : PrimeSupply := by
  intro x hlx hu
  have hx : 1900 < x := by linarith
  obtain ⟨A,B,ha,hb,hl,hh,he⟩ := prime_range hx hu
  exact ⟨A,B,ha,hb,hl,hh,he,prime_count h4 hx hu ha hh he⟩

theorem thin_primes (supply : PrimeSupply) {x : ℝ} (hlx : 2 ^ 17 < x) (hu : x ≤ 2 ^ 21) :
    ∃ (P : Finset ℕ) (b : ℕ), 1 < (b : ℝ) ∧ scale x - scale x / (2 * slots x) ≤ b ∧
      (b : ℝ) ≤ scale x ∧ b ≤ 2 * 2 ^ index x ∧
      (2 : ℝ) ^ index x / (202 * x) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ 2 ^ index x < p ∧ p ≤ b ∧
        (b : ℝ) * (1 - index x / (100 * x)) ≤ p := by
  have hx : 1900 < x := by linarith
  obtain ⟨A,B,ha,hb,hl,hh,he,hc⟩ := supply x hlx hu
  obtain ⟨hq,-,-,-,hprod⟩ := slots_bounds hx hu
  have hq2 : (2 : ℝ) ≤ slots x := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < slots x := by linarith
  have hx0 : 0 < x := by linarith
  have hm : 0 < scale x := by unfold scale; positivity
  have ha0 : 0 < A := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < B := by linarith [show 0 < scale x / (4 * slots x) by positivity]
  set w := scale x / (144 * slots x)
  have hw : 0 < w := by positivity
  have hd : B - A = 36 * w := by rw [he]; unfold w; ring
  let f := fun p : ℕ => ⌊(B - p) / w⌋₊
  have hmap : ∀ p ∈ primes A B, f p ∈ range 36 := by
    intro p hp
    obtain ⟨⟨hp1,hp2⟩,-⟩ := (mem_primes ha0.le hb0.le).mp hp
    rw [mem_range, show f p = ⌊(B - p) / w⌋₊ from rfl, Nat.floor_lt (div_nonneg (sub_nonneg.mpr hp2) hw.le),
      div_lt_iff₀ hw]
    push_cast; linarith
  obtain ⟨i,-,hi⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap
    (nonempty_range_iff.mpr (by norm_num)) (b := (2 : ℝ) ^ index x / (202 * x))
    (by simpa [nsmul_eq_mul] using hc)
  set P := (primes A B).filter fun p => f p = i
  have hp0 : (0 : ℝ) < P.card := lt_of_lt_of_le (by positivity) hi
  have hpne : P.Nonempty := card_pos.mp (by exact_mod_cast hp0)
  set b := P.max' hpne
  have hmemb := P.max'_mem hpne
  have hall : ∀ p ∈ P, ((A < p ∧ (p : ℝ) ≤ B) ∧ p.Prime) ∧
      (i : ℝ) * w ≤ B - p ∧ B - p < (i + 1 : ℝ) * w := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have h3 := (mem_primes ha0.le hb0.le).mp h1
    refine ⟨h3, ?_⟩
    rw [← h2, ← le_div_iff₀ hw, ← div_lt_iff₀ hw]
    exact ⟨Nat.floor_le (div_nonneg (sub_nonneg.mpr h3.1.2) hw.le), Nat.lt_floor_add_one _⟩
  obtain ⟨⟨⟨hb1,hb2⟩,hprime⟩,hb3,-⟩ := hall b hmemb
  have hbb : (b : ℝ) ≤ 2 * 2 ^ index x := hb2.trans hb
  refine ⟨P,b,by exact_mod_cast hprime.one_lt,hl.trans hb1.le,hb2.trans hh,by exact_mod_cast hbb,
    hi,fun p hp => ?_⟩
  obtain ⟨⟨⟨hp1,-⟩,hpr⟩,-,hp2⟩ := hall p hp
  have hpl : (2 : ℝ) ^ index x < p := ha.trans_lt hp1
  refine ⟨hpr,by exact_mod_cast hpl,P.le_max' _ hp,?_⟩
  have hdiff : (b : ℝ) - p ≤ w := by linarith
  have hb4 : 0.75 * scale x ≤ b := by
    have : scale x / (2 * slots x) ≤ scale x / 4 := by gcongr; linarith
    linarith
  obtain ⟨hr,-,hrh,-⟩ := index_bounds hx hu
  have hr' : (690 : ℝ) ≤ index x := by exact_mod_cast hr
  have hr2 : 100 * height x ≤ 108 * index x := by linarith
  have hw' : w ≤ b * (index x / (100 * x)) := by
    unfold w
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr2 hm.le) hq0.le
    have h' := mul_le_mul_of_nonneg_right hb4 (show 0 ≤ (index x : ℝ) * slots x by positivity)
    linarith only [h, h', congrArg (fun z => scale x * z) hprod]
  linarith

theorem first_primes {x : ℝ} (hx : 1900 < x) (hu : x ≤ 2 ^ 21)
    (supply : 2 ^ 17 < x → PrimeSupply) :
    ∃ (P : Finset ℕ) (b : ℕ), 690 ≤ block x ∧ 64 * logb 2 x ≤ block x ∧
      2 * logb 2 b ≤ x ∧ (2 : ℝ) ^ x / b ^ (⌊x / logb 2 b⌋₊ - 1) < 2 ^ 1391 ∧
      b ≤ 2 * 2 ^ block x ∧ (2 : ℝ) ^ block x / (202 * x) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ 2 ^ block x < p ∧ p ≤ b ∧
        (b : ℝ) * (1 - block x / (100 * x)) ≤ p := by
  unfold block
  split_ifs with h
  · obtain ⟨hr,hlo,hb,-,-⟩ := dyadic_bounds hx h
    obtain ⟨hq,-,-,-,he⟩ := slots_bounds hx hu
    have hq2 : (2 : ℝ) ≤ slots x := by exact_mod_cast hq
    have hrx : (dyadic x : ℝ) ≤ x := by nlinarith [Nat.cast_nonneg (α := ℝ) (dyadic x)]
    obtain ⟨P,b,hb1,hb2,hc,hp⟩ := prime_block hr hrx
    obtain ⟨hfit,hd⟩ := dyadic_fit hx h (b := b) (by exact_mod_cast hb1) (by exact_mod_cast hb2)
    with_reducible_and_instances exact ⟨P,b,hr,hlo,hfit,hd,hb2,hc,hp⟩
  · obtain ⟨P,b,hb,hl,hh,hb2,hc,hp⟩ := thin_primes (supply (by linarith)) (by linarith) hu
    obtain ⟨hfit,hd⟩ := fit_filler hx hu hb hl hh
    obtain ⟨hr,hlo,-⟩ := index_bounds hx hu
    with_reducible_and_instances exact ⟨P,b,hr,hlo,hfit,hd,hb2,hc,hp⟩

theorem first_setup (n : ℕ) (large : 3900 < n.log2 + 1)
    (hu : t 3 n ≤ 2 ^ 21) (supply : 2 ^ 17 < t 3 n → PrimeSupply) :
    ∃ σ : Setup, σ.h = 3 ∧ σ.m = n ∧ σ.F = σ.Ffull ∧ σ.D0 < 2 ^ 1391 := by
  have hx := Young.Filler.t_gt' (Or.inl rfl : (3 : ℕ) = 3 ∨ 3 = 6) large
  obtain ⟨P,b,hr,hrlo,hfit,hd,hb2,hc,hp⟩ := first_primes hx hu supply
  rw [← Young.Filler.X_eq' (Or.inl rfl : (3 : ℕ) = 3 ∨ 3 = 6) large] at hd
  let σ : Setup := {
    h := 3, m := n, b := b, P := P, h_cases := Or.inl rfl, large := large
    prime := fun p h => (hp p h).1
    gt := fun p h => (hp p h).2.1
    le := fun p h => (hp p h).2.2.1
    b_le := hb2
    lower := fun p h => (hp p h).2.2.2
    card := by rw [P0_eq]; exact hc
    F := FullF 3 n b, F_sub := subset_refl _, F_big := Nat.le_add_right _ _
    fit := hfit, r_lo := hrlo, r_ge := hr }
  refine ⟨σ,rfl,rfl,rfl,?_⟩
  dsimp only [Setup.D0, Setup.k, σ]
  with_reducible_and_instances exact hd

theorem first_eligible (σ : Setup) (hd : σ.D0 < 2 ^ 1391) (G : ℕ → Prop)
    (all : ∀ m, 0 < m → m < 2 ^ 1391 → G m) : σ.Eligible G 1391 := by
  intro ω hω a ha
  have ha0 := (σ.factor_lt ω hω a ha).1
  have hbound : (a : ℝ) ≤ σ.D0 := by
    obtain ⟨hf,hp⟩ := mem_product.mp hω
    simp only [Setup.toList, List.mem_cons, List.mem_ofFn] at ha
    rcases ha with rfl | ⟨i,rfl⟩
    · exact (σ.basic.F_mem _ hf).2
    · exact (Nat.cast_le.mpr (σ.le _ (Fintype.mem_piFinset.mp hp i))).trans σ.basic.b_le_D0
  have ha' : a < 2 ^ 1391 := by
    have hR : (a : ℝ) < 2 ^ 1391 := by
      with_reducible_and_instances exact hbound.trans_lt hd
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow, Nat.cast_ofNat]
    with_reducible_and_instances exact hR
  exact ⟨ha0,ha',all a ha0 ha'⟩

theorem full_loss (σ : Setup) (hf : σ.F = σ.Ffull) : σ.FewFillers ∧ σ.SmallLoss := by
  have he : σ.Ω = σ.Ωf := by unfold Setup.Ω Setup.Ωf; rw [hf]
  have hp : (σ.Ω.card : ℝ) ≠ 0 := by exact_mod_cast (σ.Ω_nonempty σ.basic).card_pos.ne'
  constructor
  · unfold Setup.FewFillers; simp [hf]
  · unfold Setup.SmallLoss
    rw [← he, div_self hp]; norm_num

end Young.Window
