import Young.Two

open Finset ButsonTowers.ShortIntervalBound
open scoped Classical
namespace Young.Explicit.Two

def predecessorAt (t z : ℕ) := 2^t*z+1
noncomputable def lostAt (t s : ℕ) := (missedAt t s).image (predecessorAt t)
noncomputable def lossAt (t s : ℕ) : ℝ := 2^10/((2:ℝ)^t*s^11)

theorem cost_of_loss_at {w r : ℕ} (few : FewAt w) (reps : Balanced.ShortAt r) {s : ℕ}
    (lo : 100000 ≤ s) (hi : s ≤ Balanced.cap) :
    recip (lostAt (w+r+11) s) ≤ lossAt (w+r+11) s := by
  let t := w+r+11
  have hs : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  let M : ℝ := (2:ℝ)^t * 2^(s-1)
  have pos : 0 < M := by unfold M; positivity
  have bound : recip (lostAt t s) ≤ (lostAt t s).card * (1/M) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    have le := (mem_Ico.mp (mem_filter.mp hz).1).1
    apply one_div_le_one_div_of_le pos
    unfold M predecessorAt
    exact_mod_cast (Nat.mul_le_mul_left (2^t) le).trans (Nat.le_add_right _ 1)
  have size : ((lostAt t s).card:ℝ)*s^11 ≤ 2^9*(2:ℝ)^s := by
    exact_mod_cast (Nat.mul_le_mul_right (s^11)
      (show (lostAt t s).card ≤ (missedAt t s).card from card_image_le)).trans (exceptional_count_at few reps lo hi)
  apply bound.trans
  unfold lossAt M
  rw [show (2:ℝ)^s = 2^(s-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at size
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ((lostAt t s).card*s^11 : ℝ)*2^t := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right size (by positivity : (0:ℝ) ≤ 2^t)).trans_eq (by ring)

def PrimeWindowsAt (t k : ℕ) (B y : ℝ) : Prop :=
  ∃ P S : Finset ℕ, (∀ s ∈ S, 100000 ≤ s ∧ s ≤ Balanced.cap) ∧
    B + ∑ s ∈ S, lossAt t s ≤ recip P ∧ (⌊y/64⌋₊:ℝ) + 2*P.card ≤ y ∧
    ∀ p ∈ P, p.Prime ∧ Odd p ∧ Explicit.PrimeData y k p ∧
      ∃ s ∈ S, ∃ z ∈ Ico (2^(s-1)) (2^s), p = predecessorAt t z

theorem retained_at {w r k : ℕ} {B D y : ℝ} (few : FewAt w) (reps : Balanced.ShortAt r)
    (input : PrimeWindowsAt (w+r+11) k B y) (budget : D^2 ≤ B)
    (widths : WidthsThrough ⌊y⌋₊ k) : EvidenceAt D y := by
  let t := w+r+11
  obtain ⟨P,S,rangeS,large,size,good⟩ := input
  let Q := P.filter fun p => ∀ s ∈ S, p ∉ lostAt t s
  have sub : Q ⊆ P := filter_subset _ _
  have drop : recip (P \ Q) ≤ ∑ s ∈ S, lossAt t s := by
    calc
      _ ≤ ∑ p ∈ P \ Q, ∑ s ∈ S, if p ∈ lostAt t s then 1/(p:ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨mem,no⟩ := mem_sdiff.mp hp
        have h : ¬∀ s ∈ S, p ∉ lostAt t s := fun h => no (mem_filter.mpr ⟨mem,h⟩)
        push Not at h
        obtain ⟨s,hs,yes⟩ := h
        exact (if_pos yes).symm.le.trans (single_le_sum
          (f := fun s => if p ∈ lostAt t s then 1/(p:ℝ) else 0)
          (fun i _ => by split <;> positivity) hs)
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro s hs
        rw [← sum_filter]
        apply le_trans _ (cost_of_loss_at few reps (rangeS s hs).1 (rangeS s hs).2)
        exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
          (fun p _ _ => by positivity)
  have sum : recip (P \ Q) + recip Q = recip P := sum_sdiff sub
  apply scaleEvidenceFor (P := Q) widths (by linarith only [drop,sum,large,budget])
    (by have : (Q.card:ℝ) ≤ P.card := by exact_mod_cast card_le_card sub
        linarith)
  intro p hp
  obtain ⟨pr,odd,data,s,hs,z,hz,eq⟩ := good p (sub hp)
  refine ⟨pr,odd,?_,data⟩
  have pack : PacketAt t z := by
    by_contra no
    exact (mem_filter.mp hp).2 s hs (mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,no⟩,eq.symm⟩)
  obtain ⟨v,pos,e,sq,col⟩ := pack
  rw [eq,predecessorAt,Nat.add_sub_cancel]
  exact largePower (certificateWidth sq col) e.ge

def predecessorPrime := predecessorAt 2775
noncomputable def lost := lostAt 2775
noncomputable def loss := lossAt 2775
def PrimeWindows := PrimeWindowsAt 2775 3692 (10^26)

theorem cost_of_loss (few : Few) (reps : Short) {s : ℕ}
    (lo : 100000 ≤ s) (hi : s ≤ Balanced.cap) : recip (lost s) ≤ loss s := by
  exact cost_of_loss_at (w := 1839) (r := 925) few reps lo hi

theorem retained (few : Few) (reps : Short) {y : ℝ} (input : PrimeWindows y)
    (widths : WidthsThrough ⌊y⌋₊ 3692) : Evidence y := by
  obtain ⟨S,A,W,hS,rest⟩ := retained_at (w := 1839) (r := 925) (D := 10^13)
    (k := 3692) (B := 10^26) few reps input (by norm_num) widths
  exact ⟨S,A,W,by norm_num at hS ⊢; exact hS,rest⟩

theorem on_interval (weak : Weak) (res : Balanced.RepsAt 921) (few : Few)
    (x : ℝ) (hx : tower 2900 ≤ x) (upper : x ≤ tower 8500)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → PrimeWindows y) :
    x/3264000000 < (orders ⌊x⌋₊).card := by
  have xp := lt_of_lt_of_le (by unfold tower; positivity : 0 < tower 2900) hx
  apply cutoff_pos x xp
  intro y lo hi
  apply retained few (short res) (est y lo hi)
  intro n hn h
  have le := (Nat.cast_le.mpr h).trans (Nat.floor_le (show 0 ≤ y by linarith))
  have lim : n < 2^Balanced.cap := by
    exact_mod_cast le.trans_lt (Balanced.below_cap (hi.trans upper)
      (by rw [Balanced.topIndex_eq]; decide))
  obtain ⟨v,_,eq,sq,col⟩ := exactPackets weak res n hn lim
  exact ⟨v,by omega,certificateWidth sq col⟩

def UpperRange := ∀ x : ℝ, tower 8500 ≤ x → x/3264000000 < (orders ⌊x⌋₊).card

def Windows := ∀ x : ℝ, tower 2900 ≤ x → x ≤ tower 8500 →
  ∀ y : ℝ, x/2000 ≤ y → y ≤ x → PrimeWindows y

theorem cutoff (weak : Weak) (res : Balanced.RepsAt 921) (few : Few)
    (est : Windows) (above : UpperRange) (x : ℝ) (hx : tower 2900 ≤ x) :
    x/3264000000 < (orders ⌊x⌋₊).card := by
  rcases le_total x (tower 8500) with hi|hi
  · exact on_interval weak res few x hx hi (est x hx hi)
  exact above x hi

theorem uniform (weak : Weak) (res : Balanced.RepsAt 921) (few : Few)
    (est : Windows) (above : UpperRange) (x : ℝ) (hx : 1 ≤ x) :
    x / 2^3693 ≤ (orders ⌊x⌋₊).card := by
  by_cases hi : tower 2900 ≤ x
  · apply le_trans _ (cutoff weak res few est above x hi).le
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    exact (show (3264000000:ℝ) ≤ 2^32 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have bound := Balanced.below_cap (lt_of_not_ge hi).le (by rw [Balanced.topIndex_eq]; decide)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
  apply count_multiples hx (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by decide))
  intro n hn le
  have l := (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^3693)).trans le
  have lim : n < 2^Balanced.cap := by
    have e := (Nat.cast_le.mpr l).trans (Nat.floor_le (show 0 ≤ x by linarith))
    exact_mod_cast e.trans_lt bound
  obtain ⟨v,pos,eq,s,col⟩ := exactPackets weak res n hn lim
  exact largePower (certificateWidth s col) eq.ge

theorem upper_of_products (input : Balanced.BalancedProducts)
    (reps : Balanced.ResidueProducts (2^32000)) (upperInput : Products 3)
    (est : ∀ x : ℝ, tower 8500 ≤ x →
      ∀ y : ℝ, x/2000 ≤ y → y ≤ x → MomentEstimates y) : UpperRange :=
  fun x hx => Balanced.cutoff_of_products input reps upperInput x hx (est x hx)

end Young.Explicit.Two
