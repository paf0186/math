import Young.Fourier

open Finset
open scoped Classical
namespace Young.Explicit

theorem count_multiples {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (big : 1 < M)
    (all : ∀ n : ℕ, 0 < n → M*n ≤ ⌊x⌋₊ → H (M*n)) :
    x / M ≤ (orders ⌊x⌋₊).card := by
  let N := ⌊x/M⌋₊
  let T := (Icc 1 N).image (M * ·)
  have mp : 0 < M := by omega
  have sub : insert 1 T ⊆ orders ⌊x⌋₊ := by
    intro m hm
    rcases mem_insert.mp hm with rfl|h
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa)⟩,H.one⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨np,nle⟩ := mem_Icc.mp hn
    have le : M*n ≤ ⌊x⌋₊ := by
      have r := (Nat.cast_le.mpr nle).trans (Nat.floor_le (by positivity : 0 ≤ x/(M:ℝ)))
      rw [le_div_iff₀ (by positivity : (0:ℝ) < M),mul_comm] at r
      exact Nat.le_floor (by exact_mod_cast r)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos mp np,le⟩,all n np le⟩
  have miss : 1 ∉ T := by
    intro h
    obtain ⟨n,hn,eq⟩ := mem_image.mp h
    have := Nat.le_mul_of_pos_right M (mem_Icc.mp hn).1
    omega
  have sz := card_le_card sub
  rw [card_insert_of_notMem miss] at sz
  unfold T at sz
  rw [card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left mp e),Nat.card_Icc,
    Nat.add_sub_cancel] at sz
  exact (Nat.lt_floor_add_one (x/M)).le.trans (by exact_mod_cast sz)

theorem uniform (input : SixProducts)
    (est : ∀ x : ℝ, tower 800000 ≤ x →
      ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^777679 ≤ (orders ⌊x⌋₊).card := by
  by_cases hi : tower 800000 ≤ x
  · apply le_trans _ (smallerCutoff input x hi (est x hi)).le
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    exact (show (3264000000:ℝ) ≤ 2^32 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have bound : x < (2:ℝ)^(bits 3) := by
    apply lt_of_lt_of_le (lt_of_not_ge hi)
    rw [show bits 3 = 2^(2^towerIndex : ℕ) by rfl,← tower_eq]
    have h : 800000 ≤ towerIndex := by rw [towerIndex_eq]; decide
    unfold tower
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (pow_le_pow_right₀ (by norm_num) h))
  have g3 : G 3 = 777679 := by decide
  rw [← g3,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
  apply count_multiples hx (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by rw [g3]; decide))
  intro n hn le
  have l := (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^(G 3))).trans le
  have lim : n < 2^(bits 3) := by
    have e := (Nat.cast_le.mpr l).trans (Nat.floor_le (show 0 ≤ x by linarith))
    exact_mod_cast e.trans_lt bound
  obtain ⟨v,pos,eq,s,col⟩ := allExact input 3 n hn lim
  exact largePower (certificateWidth s col) eq.ge

end Young.Explicit
