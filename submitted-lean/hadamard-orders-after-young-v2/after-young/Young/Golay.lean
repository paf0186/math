import Young.TwoCount

open Finset ButsonTowers.ShortIntervalBound
open scoped Classical
namespace Young.Explicit.Golay

def Weak := Balanced.Stage 1703 Balanced.cap 9
def Few := Two.FewAt 1135
def PrimeWindows := Two.PrimeWindowsAt 1719 2284 (2^79/10)
def Windows := ∀ x : ℝ, tower 1800 ≤ x → x ≤ tower 2900 →
  ∀ y : ℝ, x/2000 ≤ y → y ≤ x → PrimeWindows y

theorem short (res : Balanced.RepsAt 569) : Balanced.ShortAt 573 :=
  Balanced.shortAt (w := 569) (by decide) res

theorem exactPackets (weak : Weak) (res : Balanced.RepsAt 569) :
    ∀ n : ℕ, 0 < n → n < 2^Balanced.cap → PacketAt 2285 n :=
  Balanced.finishAt (u := 1703) (w := 573) (by decide) weak (short res)

theorem exceptional_count (few : Few) (res : Balanced.RepsAt 569) {s : ℕ}
    (lo : 100000 ≤ s) (hi : s ≤ Balanced.cap) :
    (Two.missedAt 1719 s).card*s^11 ≤ 2^9*2^s :=
  Two.exceptional_count_at (w := 1135) few (short res) lo hi

theorem retained (few : Few) (res : Balanced.RepsAt 569) {y : ℝ} (input : PrimeWindows y)
    (widths : WidthsThrough ⌊y⌋₊ 2284) : EvidenceAt (2*10^11) y :=
  Two.retained_at (w := 1135) (r := 573) (k := 2284) (B := 2^79/10)
    few (short res) input (by norm_num) widths

noncomputable def rate : ℝ := mainTerm - 1/(2*10^11)

theorem numerical (x : ℝ) (hx : 0 < x) :
    x/3264000000 < 33/10^11*x ∧ 33/10^11*x < ∑ z ∈ grid, rate * scale x z := by
  unfold grid scale edge rate mainTerm
  rw [sum_product]
  norm_num [sum_range_succ]
  constructor <;> linarith

theorem on_interval (weak : Weak) (res : Balanced.RepsAt 569) (few : Few)
    (x : ℝ) (hx : tower 1800 ≤ x) (upper : x ≤ tower 2900)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → PrimeWindows y) :
    x/3264000000 < (orders ⌊x⌋₊).card := by
  have xp := lt_of_lt_of_le (by unfold tower; positivity : 0 < tower 1800) hx
  obtain ⟨a,b⟩ := numerical x xp
  apply (a.trans b).trans_le
  apply grid_count xp
  intro z hz
  obtain ⟨lo,hi⟩ := scale_bounds xp hz
  have yp := (show 0 < x/2000 by positivity).trans_le lo
  apply supportAt (D := 2*10^11) (by norm_num) yp.le
  apply retained few res (est _ lo hi)
  intro n hn h
  have le := (Nat.cast_le.mpr h).trans (Nat.floor_le yp.le)
  have lim : n < 2^Balanced.cap := by
    exact_mod_cast le.trans_lt (Balanced.below_cap (hi.trans upper)
      (by rw [Balanced.topIndex_eq]; decide))
  obtain ⟨v,_,eq,sq,col⟩ := exactPackets weak res n hn lim
  exact ⟨v,by omega,certificateWidth sq col⟩

theorem earlier_inputs (weak : Weak) (res : Balanced.RepsAt 569) (few : Few) :
    Two.Weak ∧ Balanced.RepsAt 921 ∧ Two.Few := by
  refine ⟨?_,?_,?_⟩
  · intro n hn h
    obtain ⟨e,he,p⟩ := weak n hn h
    exact ⟨e,he,packetAt_widen (by decide : 1703 ≤ 2759) p⟩
  · intro q R odd lo hi
    obtain ⟨P,op,m,b,p⟩ := res q R odd lo hi
    exact ⟨P,op,m,b,packetAt_widen (by decide : 569 ≤ 921) p⟩
  · intro v lo hi
    apply le_trans _ (few v lo hi)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro n hn
    obtain ⟨mem,no⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem,?_⟩
    rintro ⟨e,he,p⟩
    exact no ⟨e,he,packetAt_widen (by decide : 1135 ≤ 1839) p⟩

theorem cutoff (weak : Weak) (res : Balanced.RepsAt 569) (few : Few)
    (est : Windows) (prev : Two.Windows) (above : Two.UpperRange)
    (x : ℝ) (hx : tower 1800 ≤ x) : x/3264000000 < (orders ⌊x⌋₊).card := by
  rcases le_total x (tower 2900) with hi|hi
  · exact on_interval weak res few x hx hi (est x hx hi)
  obtain ⟨w,r,f⟩ := earlier_inputs weak res few
  exact Two.cutoff w r f prev above x hi

theorem uniform (weak : Weak) (res : Balanced.RepsAt 569) (few : Few)
    (est : Windows) (prev : Two.Windows) (above : Two.UpperRange) (x : ℝ) (hx : 1 ≤ x) :
    x / 2^2285 ≤ (orders ⌊x⌋₊).card := by
  by_cases hi : tower 1800 ≤ x
  · apply le_trans _ (cutoff weak res few est prev above x hi).le
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    exact (show (3264000000:ℝ) ≤ 2^32 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have bound := Balanced.below_cap (lt_of_not_ge hi).le (by rw [Balanced.topIndex_eq]; decide)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
  apply count_multiples hx (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by decide))
  intro n hn le
  have l := (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^2285)).trans le
  have lim : n < 2^Balanced.cap := by
    have e := (Nat.cast_le.mpr l).trans (Nat.floor_le (show 0 ≤ x by linarith))
    exact_mod_cast e.trans_lt bound
  obtain ⟨v,pos,eq,s,col⟩ := exactPackets weak res n hn lim
  exact largePower (certificateWidth s col) eq.ge

end Young.Explicit.Golay
