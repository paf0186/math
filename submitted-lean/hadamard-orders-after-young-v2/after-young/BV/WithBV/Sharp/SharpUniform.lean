/- Source: codex-young-two, GolayProof, SharpUniform.lean. -/
import WithBV.Sharp.SharpCutoff
import WithBV.Sharp.MeshUniform

/-! The exceptional count at the new costs, following MeshUniform. -/

open Finset Young.Explicit Young.Explicit3
open ReviewCutoff (D BMORTheorem12)
open ButsonTowers.ShortIntervalBound hiding tower
open ButsonTowers.ShortIntervalLengths
open scoped Classical

namespace Young.Published

set_option exponentiation.threshold 4000

theorem block (h : BMORTheorem12) (s : ℕ) (hs : 1 ≤ s)
    (lim : s ≤ Balanced.cap) : 16 * (Two.missedAt 1677 s).card ≤ 2^s := by
  by_cases lo : 100000 ≤ s
  · have bad : (Two.missedAt 1677 s).card * s^11 ≤ 2^9 * 2^s :=
      Two.exceptional_count_at (few h) (short h) lo lim
    have b : 8192 ≤ s^11 := (show 8192 ≤ (4:ℕ)^11 by decide).trans
      (Nat.pow_le_pow_left (by omega) _)
    have := (Nat.mul_le_mul_left _ b).trans bad
    omega
  have eq : Two.missedAt 1677 s = ∅ := by
    rw [Two.missedAt,filter_eq_empty_iff]
    intro n hn no
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    have hp : 0 < n := lt_of_lt_of_le (by positivity) hl
    have cap : s ≤ bits 1 := (show s ≤ 100000 by omega).trans (by decide)
    exact no (packetAt_widen (by decide : 1513 ≤ 1677)
      (MeshUniform.small cap n hp hu))
  simp [eq]

noncomputable def misses (R : ℕ) : Finset ℕ :=
  (Ico 1 (2^R)).filter fun n => ¬PacketAt 1677 n

theorem sparse (h : BMORTheorem12) (R : ℕ) (lim : R ≤ Balanced.cap) :
    8 * (misses R).card ≤ 2^R := by
  induction R with
  | zero => simp [misses]
  | succ r ih =>
    have sub : misses (r+1) ⊆ misses r ∪ Two.missedAt 1677 (r+1) := by
      intro n hn
      obtain ⟨⟨lo,hi⟩,bad⟩ := by simpa only [misses,mem_filter,mem_Ico] using hn
      rw [mem_union]
      rcases lt_or_ge n (2^r) with l|l
      · exact Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,l⟩,bad⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,hi⟩,bad⟩)
    have count := (card_le_card sub).trans (card_union_le ..)
    have fewBad := block h (r+1) (by omega) lim
    have prev := ih (by omega)
    rw [pow_succ] at fewBad ⊢
    omega

theorem good_half (h : BMORTheorem12) (N : ℕ) (lim : N < 2^Balanced.cap) :
    N ≤ 2 * ((Icc 1 N).filter (PacketAt 1677)).card := by
  rcases Nat.eq_zero_or_pos N with rfl|np
  · exact Nat.zero_le _
  have upper : N < 2^(N.log2+1) := (Nat.log2_lt np.ne').mp (by omega)
  have lower : 2^N.log2 ≤ N := (Nat.le_log2 np.ne').mp le_rfl
  have bound := sparse h (N.log2+1) ((Nat.log2_lt np.ne').mpr lim)
  have sub : ((Icc 1 N).filter fun n => ¬PacketAt 1677 n) ⊆ misses (N.log2+1) := by
    intro n hn
    obtain ⟨mem,no⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi.trans_lt upper⟩,no⟩
  have bad := card_le_card sub
  have split := card_filter_add_card_filter_not (s := Icc 1 N) (PacketAt 1677)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at split
  rw [pow_succ] at bound
  omega

/-- A positive initial segment with many packet lengths gives that many
distinct matrix orders after scaling, plus order one. -/
theorem count_half {w : ℕ} {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (big : 1 < M)
    (many : ∀ N : ℕ, (N:ℝ) ≤ x → N ≤ 2 * ((Icc 1 N).filter (PacketAt w)).card)
    (all : ∀ n : ℕ, PacketAt w n → H (M*n)) :
    x / M / 2 ≤ (orders ⌊x⌋₊).card := by
  let N := ⌊x/M⌋₊
  let T := ((Icc 1 N).filter (PacketAt w)).image (M * ·)
  have mp : 0 < M := by omega
  have sub : insert 1 T ⊆ orders ⌊x⌋₊ := by
    intro m hm
    rcases mem_insert.mp hm with rfl|h
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa)⟩,H.one⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨mem,p⟩ := mem_filter.mp hn
    obtain ⟨np,nle⟩ := mem_Icc.mp mem
    have le : M*n ≤ ⌊x⌋₊ := by
      have r := (Nat.cast_le.mpr nle).trans (Nat.floor_le (by positivity : 0 ≤ x/(M:ℝ)))
      rw [le_div_iff₀ (by positivity : (0:ℝ) < M),mul_comm] at r
      exact Nat.le_floor (by exact_mod_cast r)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos mp np,le⟩,all n p⟩
  have miss : 1 ∉ T := by
    intro h
    obtain ⟨n,hn,eq⟩ := mem_image.mp h
    have := Nat.le_mul_of_pos_right M (mem_Icc.mp (mem_filter.mp hn).1).1
    omega
  have sz := card_le_card sub
  rw [card_insert_of_notMem miss] at sz
  unfold T at sz
  rw [card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left mp e)] at sz
  have bound : (N:ℝ) ≤ x := (Nat.floor_le (by positivity : 0 ≤ x/(M:ℝ))).trans
    (div_le_self (by linarith) (by exact_mod_cast (show 1 ≤ M by omega)))
  have half := many N bound
  have le : N+1 ≤ 2 * (orders ⌊x⌋₊).card := by omega
  have rounded : x / M < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have le' : (N:ℝ)+1 ≤ 2 * ((orders ⌊x⌋₊).card:ℝ) := by exact_mod_cast le
  linarith

theorem uniform_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^1678 ≤ D x := by
  by_cases hi : tower 1769 ≤ x
  · apply le_trans _ (cutoff_weak bmor helfgott x hi).le
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    exact (show (3264000000:ℝ) ≤ 2^32 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have bound := Balanced.below_cap (lt_of_not_ge hi).le (by rw [Balanced.topIndex_eq]; decide)
  have eq : x / (2:ℝ)^1678 = x / ((2^1677:ℕ):ℝ) / 2 := by
    rw [div_div,Nat.cast_pow,Nat.cast_ofNat,← pow_succ]
  rw [eq]
  apply count_half (w := 1677) hx (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by decide))
  · intro N hn
    exact good_half bmor N (by exact_mod_cast hn.trans_lt bound)
  · intro n p
    obtain ⟨v,_,eqv,s,col⟩ := p
    exact largePower (certificateWidth s col) eqv.ge

theorem sharp_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak) :
    (∀ x : ℝ, 1 ≤ x → x / 2^1678 ≤ D x) ∧
    (∀ x : ℝ, tower 1769 ≤ x → x / 3264000000 < D x) :=
  ⟨uniform_weak bmor helfgott, cutoff_weak bmor helfgott⟩

theorem uniform (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^1678 ≤ D x :=
  uniform_weak bmor (helfgottWeak_of_main helfgott) x hx

theorem sharp (bmor : BMORTheorem12) (helfgott : HelfgottMain) :
    (∀ x : ℝ, 1 ≤ x → x / 2^1678 ≤ D x) ∧
    (∀ x : ℝ, tower 1769 ≤ x → x / 3264000000 < D x) :=
  sharp_weak bmor (helfgottWeak_of_main helfgott)

end Young.Published
