import WholeLines.Relation
import WholeLines.Isolation

/-! Control of the pair residuals by two sampled Gram statistics. -/
open Finset Matrix
noncomputable section
namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ} {R C : Finset I}

def rowDouble (H : Matrix I I ℚ) (R : Finset I) (A : PairIndex I) :=
  ∑ B ∈ sampledPairs R, ∑ L ∈ sampledPairs R,
    if B = L then 0 else centeredGram H A B ^ 2 * centeredGram H A L ^ 2

theorem row_double_nonneg (H : Matrix I I ℚ) (R : Finset I) (A : PairIndex I) :
    0 ≤ rowDouble H R A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem partner_coupling {A B : PairIndex I} (hb : B ∈ sampledPairs R)
    (hw : 1/2 < |centeredGram H A B|) :
    ∑ L ∈ (sampledPairs R).erase B, centeredGram H A L ^ 2 ≤ 4 * rowDouble H R A := by
  have ht : 1 ≤ 4 * centeredGram H A B ^ 2 := by nlinarith [sq_abs (centeredGram H A B)]
  let f (X L : PairIndex I) := if X = L then (0:ℚ) else
    centeredGram H A X ^ 2 * centeredGram H A L ^ 2
  have hp (X L : PairIndex I) : 0 ≤ f X L := by unfold f; split <;> positivity
  have hs : (∑ L ∈ (sampledPairs R).erase B, f B L) ≤ rowDouble H R A := by
    refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => hp _ _)).trans ?_
    exact single_le_sum (f := fun X => ∑ L ∈ sampledPairs R, f X L)
      (fun _ _ => sum_nonneg fun _ _ => hp _ _) hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℚ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro L hL
  simp only [f,ite_eq_right (mem_erase.mp hL).1.symm,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) ht

theorem small_pairs_subset (H : Matrix I I ℚ) (R : Finset I) :
    SmallPairs H R ⊆ sampledPairs R := filter_subset _ _

theorem small_coupling (H : Matrix I I ℚ) (R : Finset I) :
    (∑ A ∈ SmallPairs H R, ∑ B ∈ sampledPairs R \ SmallPairs H R,
      centeredGram H A B^2) ≤ 4 * sampledDoubleMass H R := by
  let S := sampledPairs R
  let V := SmallPairs H R
  rw [sum_comm]
  have h (B : PairIndex I) (hb : B ∈ S \ V) :
      (∑ A ∈ V, centeredGram H A B ^ 2) ≤ 4 * rowDouble H R B := by
    obtain ⟨hb',hb''⟩ := mem_sdiff.mp hb
    have hn : ¬∀ A ∈ S, |centeredGram H B A| ≤ 1/2 :=
      fun h => hb'' (mem_filter.mpr ⟨hb',h⟩)
    push Not at hn
    obtain ⟨A,ha,hw⟩ := hn
    have hv : V ⊆ S.erase A := by
      intro L hL
      refine mem_erase.mpr ⟨?_,small_pairs_subset H R hL⟩
      intro he
      subst L
      have hg := (mem_filter.mp hL).2 B hb'
      rw [centered_gram_symm] at hg
      exact hw.not_ge hg
    simp_rw [fun A => centered_gram_symm H A B]
    exact (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => sq_nonneg _)).trans
      (partner_coupling ha hw)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun B _ _ => row_double_nonneg H R B)) (by norm_num)

theorem energy_part (R : Finset I) (x : I → ℚ) {S : Finset (PairIndex I)}
    (hs : S ⊆ sampledPairs R) (A : PairIndex I) :
    (∑ L ∈ S, centeredGram H A L * pairCoeff x L)^2 ≤
      (∑ L ∈ S, centeredGram H A L^2) * pairEnergy R x :=
  (sum_mul_sq_le_sq_mul_sq S (centeredGram H A) (pairCoeff x)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))

theorem large_residual (x : I → ℚ) {A B : PairIndex I} (ha : A ∈ sampledPairs R)
    (hb : B ∈ sampledPairs R) (hw : 1/2 < |centeredGram H A B|) :
    (pairCoeff x A + centeredGram H A B * pairCoeff x B)^2 ≤
    2*(∑ L ∈ sampledPairs R, rowError H R x L^2) + 8*sampledDoubleMass H R * pairEnergy R x := by
  have ht : 0 ≤ pairEnergy R x := sum_nonneg fun _ _ => sq_nonneg _
  have hD : rowDouble H R A ≤ sampledDoubleMass H R :=
    single_le_sum (f := rowDouble H R) (fun _ _ => row_double_nonneg _ _ _) ha
  have hr := (energy_part (H := H) R x (erase_subset B (sampledPairs R)) A).trans
    (mul_le_mul_of_nonneg_right ((partner_coupling hb hw).trans
      (mul_le_mul_of_nonneg_left hD (by norm_num))) ht)
  have he : rowError H R x A ^ 2 ≤ ∑ L ∈ sampledPairs R, rowError H R x L ^ 2 :=
    single_le_sum (fun _ _ => sq_nonneg _) ha
  let q := ∑ L ∈ (sampledPairs R).erase B, centeredGram H A L * pairCoeff x L
  have hq : rowError H R x A = pairCoeff x A + centeredGram H A B * pairCoeff x B + q := by
    unfold rowError q
    rw [add_assoc,add_sum_erase _ (fun L => centeredGram H A L * pairCoeff x L) hb]
  change q^2 ≤ _ at hr
  rw [hq] at he
  nlinarith only [he,hr,sq_nonneg (pairCoeff x A + centeredGram H A B * pairCoeff x B + 2*q)]

def compressedRow (H : Matrix I I ℚ) (R : Finset I) (x : I → ℚ) (A : PairIndex I) :=
  pairCoeff x A + ∑ B ∈ SmallPairs H R, centeredGram H A B * pairCoeff x B

theorem small_quadratic (hh : ButsonTowers.IsHadamard H)
    (hi : isolatedPairs H R = SmallPairs H R)
    (hd : sampledDoubleMass H R ≤ 1/64) (hf : sampledOffdiagSq H R ≤ 1/64)
    (x : I → ℚ) :
    (1/4) * (∑ A ∈ SmallPairs H R, pairCoeff x A^2) ≤
      ∑ A ∈ SmallPairs H R, pairCoeff x A * compressedRow H R x A := by
  let V := SmallPairs H R
  let y : PairIndex I → ℝ := fun A => if A ∈ V then (pairCoeff x A : ℝ) else 0
  have hy (A : PairIndex I) (ha : A ∉ isolatedPairs H R) : y A = 0 := by
    rw [hi] at ha
    exact ite_eq_right ha
  have h := sampled_spectral_isolation hh R (d := 1/8) (f := 1/8) (by norm_num) (by norm_num)
    (by norm_num; exact hd) (by norm_num; exact hf) (t := 3/4) (by norm_num) (by norm_num) y hy
  have hl : lengthSq y = ((∑ A ∈ V, pairCoeff x A ^ 2 : ℚ) : ℝ) := by
    rw [lengthSq, Rat.cast_sum,← sum_subset (subset_univ V) (f := fun a => y a ^ 2)
      (fun A _ ha => by simp [y,ha])]
    exact sum_congr rfl fun A ha => by simp [y,ha]
  have he (A : PairIndex I) (ha : A ∈ V) :
      ((1 + sampledError H R) *ᵥ y) A = (compressedRow H R x A : ℝ) := by
    rw [Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,Matrix.mulVec,dotProduct]
    rw [← sum_subset (subset_univ V) (f := fun B => sampledError H R A B * y B)
      (fun B _ hb => by simp [y,hb])]
    simp only [compressedRow,Rat.cast_add,Rat.cast_sum]
    refine congrArg₂ (· + ·) (by simp [y,ha]) (sum_congr rfl ?_)
    intro B hb
    have ha' := small_pairs_subset H R ha
    have hb' := small_pairs_subset H R hb
    simp only [sampledError,ha',hb',true_and,ite_true,y,show B ∈ V from hb,Rat.cast_mul]
  have hr : y ⬝ᵥ ((1 + sampledError H R) *ᵥ y) =
      ((∑ A ∈ V, pairCoeff x A * compressedRow H R x A : ℚ) : ℝ) := by
    rw [dotProduct,Rat.cast_sum,← sum_subset (subset_univ V)
      (f := fun A => y A * ((1 + sampledError H R) *ᵥ y) A) (fun A _ ha => by simp [y,ha])]
    exact sum_congr rfl fun A ha => by rw [he A ha]; simp [y,ha]
  rw [hl,hr,show (1:ℝ)-3/4=1/4 by norm_num] at h
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  exact h

theorem small_residual (hh : ButsonTowers.IsHadamard H)
    (hi : isolatedPairs H R = SmallPairs H R)
    (hd : sampledDoubleMass H R ≤ 1/64) (hf : sampledOffdiagSq H R ≤ 1/64)
    (x : I → ℚ) :
    (∑ A ∈ SmallPairs H R, pairCoeff x A^2) ≤
    32*(∑ L ∈ sampledPairs R, rowError H R x L^2) + 128*sampledDoubleMass H R * pairEnergy R x := by
  let V := SmallPairs H R
  let S := sampledPairs R
  let T := ∑ A ∈ V, pairCoeff x A^2
  let F := ∑ A ∈ V, compressedRow H R x A^2
  have hv : V ⊆ S := small_pairs_subset _ _
  have hT : T ≤ 16*F := by
    have ht : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
    have hf' : 0 ≤ F := sum_nonneg fun _ _ => sq_nonneg _
    have hcs := sum_mul_sq_le_sq_mul_sq V (pairCoeff x) (compressedRow H R x)
    have hq := small_quadratic hh hi hd hf x
    have he : (1/4*T)^2 ≤ T*F :=
      (pow_le_pow_left₀ (by positivity) hq 2).trans hcs
    by_cases h0 : T = 0
    · rw [h0]; positivity
    exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne ht (Ne.symm h0))
  have he (A : PairIndex I) (_ : A ∈ V) :
      compressedRow H R x A^2 ≤ 2*rowError H R x A^2 +
        2*(∑ B ∈ S \ V, centeredGram H A B^2)*pairEnergy R x := by
    let z := ∑ B ∈ S \ V, centeredGram H A B * pairCoeff x B
    have hz : rowError H R x A = z + compressedRow H R x A := by
      unfold rowError compressedRow z
      rw [add_left_comm,← add_assoc,add_assoc (pairCoeff x A),sum_sdiff hv]
    have hu : z^2 ≤ _ := energy_part (H := H) R x (sdiff_subset (t := V)) A
    rw [hz]
    nlinarith only [hu,sq_nonneg (2*z + compressedRow H R x A)]
  have h := sum_le_sum he
  simp only [sum_add_distrib,← sum_mul,← mul_sum] at h
  have hp : 0 ≤ pairEnergy R x := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (small_coupling H R) hp
  have h2 : ∑ A ∈ V, rowError H R x A^2 ≤ ∑ A ∈ S, rowError H R x A^2 :=
    sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => sq_nonneg _)
  change F ≤ 2 * _ + 2 * _ * _ at h
  change T ≤ 32 * (∑ L ∈ S, _) + _
  unfold V S at *
  linarith only [hT,h,h1,h2]


def defect (H : Matrix I I ℚ) (r c : ℕ) (R : Finset I) :=
  sampledDoubleMass H R + sampledOffdiagSq H R + (erasedRatio (Fintype.card I) r c)^2

theorem offdiag_nonneg (H : Matrix I I ℚ) (R : Finset I) : 0 ≤ sampledOffdiagSq H R :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem defect_nonneg (H : Matrix I I ℚ) (r c : ℕ) (R : Finset I) :
    0 ≤ defect H r c R :=
  add_nonneg (add_nonneg (sampled_double_mass_nonneg H R) (offdiag_nonneg H R)) (sq_nonneg _)

theorem residual_estimate (hh : ButsonTowers.IsHadamard H)
    (hi : isolatedPairs H R = SmallPairs H R)
    (hd : defect H R.card C.card R ≤ 1/64)
    {x : I → ℚ} (hx : ∀ i ∉ R, x i = 0)
    (hs : ∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1) :
    SmallResiduals H R x (128 * defect H R.card C.card R) := by
  have hu := sampled_double_mass_nonneg H R
  have hv := offdiag_nonneg H R
  have he := sq_nonneg (erasedRatio (Fintype.card I) R.card C.card)
  unfold defect at hd ⊢
  have hk := kernel_bound hh hx hs (by nlinarith)
  have h1 := small_residual hh hi (by linarith) (by linarith) x
  have h2 : 0 ≤ ∑ A ∈ sampledPairs R, rowError H R x A^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ pairEnergy R x := sum_nonneg fun _ _ => sq_nonneg _
  have hp := mul_nonneg hu h3
  have hq := mul_nonneg hv h3
  have hr := mul_nonneg he h3
  refine ⟨?_,?_,?_⟩
  · unfold offset at hk
    linarith only [hk,hp,hq,hr,h2]
  · linarith only [h1,hk,hq,sq_nonneg (offset x)]
  · intro A ha B hb hw
    linarith only [large_residual x ha hb hw,hk,hp,hq,hr,sq_nonneg (offset x)]

end WholeLines
