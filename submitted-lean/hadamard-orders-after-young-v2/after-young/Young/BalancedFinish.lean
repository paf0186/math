import Young.BalancedLift

open ButsonTowers.ShortIntervalBound

namespace Young.Explicit.Balanced

theorem binary_small {k y : ℕ} (hk : 1 ≤ k) (hy : 0 < y) (lt : y < 2^k) :
    PacketAt (2*k-1) y := by
  induction k generalizing y with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|kp
    · have : y = 1 := by simp at lt; omega
      subst this; exact packetAt_unit
    by_cases low : y < 2^k
    · exact packetAt_widen (by omega) (ih kp hy low)
    have h2 : y/2 < 2^k := by rw [pow_succ] at lt; omega
    have h0 : 0 < y/2 := by
      have : 2^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) kp
      omega
    have p := ih kp h0 h2
    rcases Nat.mod_two_eq_zero_or_one y with e|e
    · have := Greedy.packetAt_double p
      rw [show 2*(y/2) = y by omega] at this
      exact packetAt_widen (by omega) this
    · have := packetAt_insert p packetAt_unit
      rw [show 2*(y/2)+1 = y by omega] at this
      exact packetAt_widen (by omega) this

def WeakCost (w : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q < 2^cap → ∃ e : ℕ, 1000*e ≤ 9*(q.log2+1) ∧ PacketAt w (2^e*q)

variable {u w : ℕ}

theorem eight_odd (roomW : 377 ≤ u) (weak : WeakCost u) (short : ShortAt w) {q : ℕ} (odd : Odd q)
    (lim : q < 2^cap) : PacketAt (u+w+1) (8*q) := by
  have qp : 0 < q := by obtain ⟨k,hk⟩ := odd; omega
  by_cases small : q < 2^3900
  · have p := Young.Explicit.greedyBase qp small
    have := Greedy.packetAt_pow_mul 3 p
    exact packetAt_widen (by omega) this
  push Not at small
  let v := q.log2+1
  have vlo : 3900 < v := by
    have := (Nat.le_log2 qp.ne').mpr small; omega
  have vhi : q < 2^v := (Nat.log2_lt qp.ne').mp (by omega)
  have vlow : 2^(v-1) ≤ q := (Nat.le_log2 qp.ne').mp (by omega)
  have vcap : v ≤ cap := by
    have := (Nat.log2_lt qp.ne').mpr lim; omega
  let R := v/16
  obtain ⟨P,oddP,mod,Plt,pP⟩ := short q R odd (by omega) (by omega)
  have Pq : P < q :=
    Plt.trans_le ((Nat.pow_le_pow_right (by decide) (by omega)).trans vlow)
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' Pq.le).mp mod
  have mp : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h|h
    · rw [h] at hm; omega
    · exact h
  have mq : m ≤ q - P := by
    rw [hm]; exact Nat.le_mul_of_pos_left m (Nat.two_pow_pos R)
  obtain ⟨e,he,pm⟩ := weak m mp (by omega)
  have mlog : m.log2+1 ≤ v := by
    have := (Nat.log2_lt mp.ne').mpr (show m < 2^v by omega); omega
  have eR : e ≤ R+2 := by omega
  have big := Greedy.packetAt_pow_mul (R+2-e) pm
  rw [← mul_assoc,← pow_add,show R+2-e+e = 2+R by omega,pow_add,mul_assoc,
    ← hm] at big
  have := packetAt_insert big pP
  rw [show 2*(2^2*(q-P))+2^3*P = 8*q by
    have : P ≤ q := Pq.le
    norm_num; omega] at this
  exact this

theorem eight (roomW : 377 ≤ u) (weak : WeakCost u) (short : ShortAt w) {q : ℕ} (qp : 0 < q)
    (lim : q < 2^cap) : PacketAt (u+w+1) (8*q) := by
  obtain ⟨k,r,odd,hq⟩ := Nat.exists_eq_two_pow_mul_odd qp.ne'
  have rq : r ≤ q := by
    rw [hq]; exact Nat.le_mul_of_pos_left r (Nat.two_pow_pos k)
  have := Greedy.packetAt_pow_mul k (eight_odd roomW weak short odd (by omega))
  rw [hq, Nat.mul_left_comm]
  exact this

theorem finishAt (roomW : 377 ≤ u) (weak : WeakCost u) (short : ShortAt w) :
    ∀ n : ℕ, 0 < n → n < 2^cap → PacketAt (u+w+9) n := by
  intro n hn lim
  have split := Nat.div_add_mod n 16
  have ylt := Nat.mod_lt n (show 16 > 0 by decide)
  rcases Nat.eq_zero_or_pos (n % 16) with y0|yp
  · have qp : 0 < n/16 := by omega
    have := Greedy.packetAt_double (eight roomW weak short qp (by omega))
    rw [show 2*(8*(n/16)) = n by omega] at this
    exact packetAt_widen (by omega) this
  have py : PacketAt 7 (n % 16) := binary_small (k := 4) (by omega) yp (by simpa using ylt)
  rcases Nat.eq_zero_or_pos (n/16) with q0|qp
  · rw [show n = n % 16 by omega]
    exact packetAt_widen (by omega) py
  have := packetAt_insert (eight roomW weak short qp (by omega)) py
  rw [show 2*(8*(n/16))+n%16 = n by omega] at this
  exact this

theorem finish (weak : Weak) (short : Short) : Exact :=
  finishAt (u := 6209) (w := 2075) (by decide) weak short

end Young.Explicit.Balanced
