/- Source: young/mesh-2313, SmallMesh.lean. -/
import WithBV.Sharp.SmallMeshData
import Young.ReviewGolay
import Young.Greedy

/-! The two Golay packet bases from the short gap certificate. -/

open ButsonTowers.ShortIntervalBound
namespace Young.Explicit.SmallMesh

theorem golay_packet (i a b : Nat) : PacketAt 1 (golay i a b) :=
  Greedy.packetAt_pow_mul i (ReviewGolay.lengths a b)

theorem Digit.packet (g : Digit) : PacketAt 3 g.value := by
  induction g with
  | base i a b => exact packetAt_widen (by decide) (golay_packet i a b)
  | pair i a b j c d => exact packetAt_insert (golay_packet i a b) (golay_packet j c d)
  | twice x y ih jh => exact packetAt_product ih jh

theorem select {q u : Nat} (upper : u < 8192*q) (ds : List Digit) {a : Nat}
    (ok : gaps a ds = true) (low : a*q ≤ u) (pa : a = 0 ∨ PacketAt 3 a) :
    ∃ g, (g = 0 ∨ PacketAt 3 g) ∧ g*q ≤ u ∧ u < (g+32)*q := by
  induction ds generalizing a with
  | nil =>
    simp only [gaps, decide_eq_true_eq] at ok
    exact ⟨a, pa, low, upper.trans_le (Nat.mul_le_mul_right q ok)⟩
  | cons g tail ih =>
    simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : g.value*q ≤ u
    · exact ih ok.2 h (Or.inr g.packet)
    · exact ⟨a, pa, low, (Nat.lt_of_not_ge h).trans_le (Nat.mul_le_mul_right q ok.1.2)⟩

theorem shift_packet {g i : Nat} (hi : 1 ≤ i) (p : g = 0 ∨ PacketAt 3 g) :
    PacketAt 5 (2^i+g) := by
  rcases p with rfl | p
  · rw [Nat.add_zero]
    exact packetAt_widen (by decide) (Greedy.packetAt_two_pow i)
  rw [show 2^i = 2*2^(i-1) by rw [← pow_succ']; congr 1; omega]
  exact packetAt_insert (Greedy.packetAt_two_pow _) p

theorem charge_step {l : Nat} (h : 0 < l) :
    charge l = l + 6 + charge (l-8) := by
  rcases Nat.lt_or_ge l 8 with hl | hl
  · interval_cases l <;> rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm 8, charge, Nat.add_sub_cancel]

theorem charge_mono {a b : Nat} (hab : a ≤ b) : charge a ≤ charge b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact Nat.zero_le _
    rw [charge_step ha, charge_step (ha.trans_le hab)]
    exact Nat.add_le_add (by omega) (ih (b-8) (by omega) (by omega))

def Ready (r p : Nat) : Prop :=
  (∃ k, p = 2^k ∧ r ≤ k ∧ 1 ≤ k) ∨ (∃ z, p = 2^(r+1)*z ∧ PacketAt 5 z)

theorem split {r i p : Nat} (ok : Ready (r+i+1) p) :
    ∃ q, p = 2^i*q ∧ ∀ z, PacketAt 5 z → Ready r (q*z) := by
  rcases ok with ⟨k, rfl, hk, _⟩ | ⟨x, rfl, hx⟩
  · refine ⟨2^(r+1) * 2^(k-(r+i+1)), ?_, fun z hz => Or.inr ?_⟩
    · rw [← pow_add, ← pow_add]; congr 1; omega
    · exact ⟨_, Nat.mul_assoc _ _ _, Greedy.packetAt_pow_mul _ hz⟩
  · refine ⟨2^(r+1)*2*x, ?_, fun z hz => Or.inr ⟨_, ?_, packetAt_product hx hz⟩⟩
    · rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, ← pow_succ]
      congr 2; omega
    · ring

theorem approximate {n b : Nat} (lo : 2^b ≤ n) (hi : n < 2*2^b) (hb : 1 ≤ b)
    (l r : Nat) (budget : r + charge l ≤ b) :
    ∃ p, p ≤ n ∧ 2^l*(n-p) < p ∧ Ready r p := by
  induction l using Nat.strong_induction_on generalizing r with
  | ind l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact ⟨2^b, lo, by simp only [pow_zero, one_mul]; omega,
        Or.inl ⟨b, rfl, by omega, hb⟩⟩
    rw [charge_step hl] at budget
    obtain ⟨p,hp,near,ok⟩ := ih (l-8) (by omega) (r+(l+5)+1) (by omega)
    obtain ⟨q, hq, step⟩ := split ok
    have ub : n-p < 8192*q := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2^(l-8))
      calc
        2^(l-8)*(n-p) < p := near
        _ = 2^(l+5)*q := hq
        _ ≤ 2^(l-8+13)*q :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2^(l-8)*(8192*q) := by rw [pow_add, Nat.mul_assoc]; rfl
    obtain ⟨g, pg, hg, hgap⟩ := select ub digits gaps_ok (by simp) (Or.inl rfl)
    refine ⟨q*(2^(l+5)+g), ?_, ?_, step _ (shift_packet (by omega) pg)⟩
    · rw [Nat.mul_add, Nat.mul_comm q, ← hq, Nat.mul_comm q]; omega
    · rw [Nat.mul_add, Nat.mul_comm q, ← hq, Nat.mul_comm q]
      have h : n-(p+g*q) < 32*q := by rw [Nat.add_mul] at hgap; omega
      calc
        _ < 2^l*(32*q) := Nat.mul_lt_mul_of_pos_left h (by positivity)
        _ = p := by rw [hq, pow_add, Nat.mul_assoc]; rfl
        _ ≤ _ := Nat.le_add_right _ _

theorem extend {B w L : Nat} (hb : 2 ≤ B) (prev : Golay.Packets B w)
    (cost : charge L + 1 ≤ B+L) : Golay.Packets (B+L) (w+6) := by
  intro n hn limit
  by_cases small : n < 2^B
  · exact packetAt_widen (by omega) (prev n hn small)
  let l := n.log2 + 1 - B
  have low := (Nat.le_log2 hn.ne').mpr (Nat.le_of_not_gt small)
  have high := (Nat.log2_lt hn.ne').mpr limit
  have hl : 0 < l := by unfold l; omega
  have le : l ≤ L := by unfold l; omega
  have charge_le : charge l ≤ n.log2 := by
    rw [charge_step (hl.trans_le le)] at cost
    rw [charge_step hl]
    have := charge_mono (show l-8 ≤ L-8 by omega)
    unfold l at *; omega
  have hi : n < 2*2^n.log2 := by
    rw [← pow_succ']; exact (Nat.log2_lt hn.ne').mp (by omega)
  obtain ⟨p,hp,near,ok⟩ := approximate ((Nat.le_log2 hn.ne').mp (le_refl n.log2))
    hi (by omega) l 0 (by simpa using charge_le)
  obtain ⟨z,hz,pz⟩ : ∃ z, p = 2*z ∧ PacketAt 5 z := by
    rcases ok with ⟨k, rfl, _, hk⟩ | ⟨z,rfl,pz⟩
    · refine ⟨2^(k-1), ?_, packetAt_widen (by decide) (Greedy.packetAt_two_pow _)⟩
      rw [← pow_succ']; congr 1; omega
    · exact ⟨z, rfl, pz⟩
  have hd : n-p < 2^B := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^l)
    rw [← pow_add, show l+B = n.log2+1 by unfold l; omega, pow_succ']
    exact near.trans (hp.trans_lt hi)
  rcases Nat.eq_zero_or_pos (n-p) with h | h
  · rw [show n = 2*z by omega]
    exact packetAt_widen (by omega) (Greedy.packetAt_double pz)
  have t := packetAt_insert pz (prev (n-p) h hd)
  rw [show 2*z + (n-p) = n by omega] at t
  exact packetAt_widen (by omega) t

theorem follow {b w goal : Nat} (ls : List Nat) (hb : 2 ≤ b)
    (base : Golay.Packets b w) (cert : fits b ls goal = true) :
    Golay.Packets goal (w + 6*ls.length) := by
  induction ls generalizing b w with
  | nil =>
    simp only [fits, decide_eq_true_eq] at cert
    intro n hn lt
    exact packetAt_widen (by simp) (base n hn (lt.trans_le (Nat.pow_le_pow_right (by decide) cert)))
  | cons l ls ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at cert
    rw [List.length_cons, show w+6*(ls.length+1) = w+6+6*ls.length by omega]
    exact ih (by omega : 2 ≤ b+l) (extend hb base cert.1.2) cert.2

theorem small : Golay.Packets 1402 137 := by
  have p : Golay.Packets 8 17 := by
    have e : Greedy.bseq 3 = 8 := by decide +kernel
    have h := (Greedy.bseq_iter 3).2
    rw [e] at h
    exact h
  have h := follow first (by decide : 2 ≤ 8) p first_ok
  rw [first_size] at h
  exact h

theorem large : Golay.Packets 3914 215 := by
  have h := follow rest (by decide : 2 ≤ 1402) small rest_ok
  rw [rest_size] at h
  exact h

set_option exponentiation.threshold 4000

theorem base1391 : Golay.Packets 1391 141 :=
  fun n hn h => packetAt_widen (by decide)
    (small n hn (h.trans_le (Nat.pow_le_pow_right (by decide) (by decide))))

theorem base1413 : Golay.Packets 1413 141 :=
  Greedy.greedy_range (B := 1402) (c := 137) small 11 (by decide)

theorem base3900 : Golay.Packets 3900 277 :=
  fun n hn h => packetAt_widen (by decide)
    (large n hn (h.trans_le (Nat.pow_le_pow_right (by decide) (by decide))))

theorem strong3900 : Golay.Packets 3900 215 :=
  fun n hn h => large n hn (h.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))

end Young.Explicit.SmallMesh
