import Young.BalancedDefs

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young.Explicit.Balanced

def FactorRule : Prop :=
  ∀ {P q a d H w : ℕ}, Odd P → Odd q → 1 ≤ a → a < d → 1 ≤ H → 1 ≤ w →
    P ≡ q [MOD 2^a] → (∀ u R : ℕ, Odd u → 1 ≤ R → R ≤ d-a → Rep u R H w (a-1)) →
    ∃ z : ℕ, Odd z ∧ P*z ≡ q [MOD 2^d] ∧ z < 2^(a+H*(d-a)) ∧ PacketAt (w+2) z

theorem factor : FactorRule := by
  intro P h a d H w odd _ ha ad hH hw matched reps
  let M := 2^(d)
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let z := ((P : ZMod M)⁻¹*(h : ZMod M)).val
  have cp : P.Coprime 2 := Nat.coprime_two_right.mpr odd
  have full : P*z ≡ h [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, show (z : ZMod M) = _ from
      ZMod.natCast_zmod_val ((P:ZMod M)⁻¹*(h:ZMod M)), ← mul_assoc,
      ZMod.coe_mul_inv_eq_one _ (cp.pow_right _), one_mul]
  have bound : z < M := ZMod.val_lt _
  have low : z ≡ 1 [MOD 2^a] := by
    apply Nat.ModEq.cancel_left_of_coprime ((cp.pow_right a).symm)
    rw [Nat.mul_one]
    exact (full.of_dvd (pow_dvd_pow 2 (by omega : a ≤ d))).trans matched.symm
  have parity := low.of_dvd (show 2 ∣ 2^a by
    simp [Nat.ne_of_gt ha])
  have hz : Odd z := Nat.odd_iff.mpr parity
  by_cases one : z=1
  · rw [one] at full
    exact ⟨1,by decide,full,one_lt_pow₀ (by decide) (by omega),packetAt_widen (by omega) packetAt_unit⟩
  have pos : 0 < z := by obtain ⟨k,hk⟩ := hz; omega
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ z by omega)).mp low.symm
  have htpos : t ≠ 0 := by
    intro et
    simp [et] at ht
    omega
  obtain ⟨i,Q,hQ,hi⟩ := Nat.exists_eq_two_pow_mul_odd htpos
  let j := a+i
  have hzEq : z = 1+2^j*Q := by
    dsimp [j]
    rw [pow_add,Nat.mul_assoc,← hi,← ht]
    omega
  have hpow : 2^j < 2^(d) := by
    have hQpos : 1 ≤ Q := by obtain ⟨k,hk⟩ := hQ; omega
    have hp := Nat.mul_le_mul_left (2^j) hQpos
    simp only [Nat.mul_one] at hp
    change z < 2^(d) at bound
    omega
  have hj : j < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  obtain ⟨U,_,um,ub,up⟩ := reps Q (d-j) hQ (by omega) (by unfold j; omega)
  have aj : a ≤ j := by unfold j; omega
  have corr := (um.mul_left' (2^j)).add_left 1
  rw [← pow_add,Nat.add_sub_of_le hj.le,← hzEq] at corr
  refine ⟨1+2^j*U, Nat.odd_iff.mpr ?_, (corr.mul_left P).trans full,?_,?_⟩
  · exact Eq.trans (corr.of_dvd (dvd_pow_self 2 (by omega))) (Nat.odd_iff.mp hz)
  · have size : j+H*(d-j) ≤ a+H*(d-a) := by
      have b := Nat.mul_le_mul_right (j-a) hH
      rw [one_mul] at b
      rw [show d-a = d-j+(j-a) by omega,Nat.mul_add]
      omega
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) size)
    rw [pow_add 2 j]
    have := Nat.mul_le_mul_left (2^j) ub
    rw [Nat.mul_succ] at this
    have : 2 ≤ 2^j := Nat.le_self_pow (by omega) 2
    omega
  · have u := raise_excess ⟨packetAt_unit,packetAt_widen,packetAt_product,packetAt_insert⟩
      hw (show a-1 ≤ j-1 by omega) up
    have p := packetAt_insert u packetAt_unit
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (show 1 ≤ j by omega),add_comm (2^j*U) 1] at p
    exact p

theorem Rep.raise {q R H w e f : ℕ} (h : Rep q R H w e) (wp : 1 ≤ w) (le : e ≤ f) :
    Rep q R H w f := by
  obtain ⟨P,o,m,b,p⟩ := h
  exact ⟨P,o,m,b,raise_excess ⟨packetAt_unit,packetAt_widen,packetAt_product,packetAt_insert⟩ wp le p⟩

theorem extend (rule : FactorRule) {q a d H w e : ℕ} (oq : Odd q) (ap : 1 ≤ a)
    (ad : a < d) (room : 3*a ≤ 2*d) (hp : 1 ≤ H) (wp : 1 ≤ w)
    (prev : Rep q a (H+2) (w+2) e)
    (reps : ∀ u R : ℕ, Odd u → 1 ≤ R → R ≤ d-a → Rep u R H w (a-1)) :
    Rep q d (H+2) (w+2) (e+1) := by
  obtain ⟨P,po,pm,pb,pa⟩ := prev
  obtain ⟨z,zo,zm,zb,za⟩ := rule po oq ap ad hp wp pm reps
  refine ⟨P*z,po.mul zo,zm,?_,?_⟩
  · apply (Nat.mul_lt_mul_of_lt_of_lt pb zb).trans_le
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_sub]
    have := Nat.mul_le_mul_left H ad.le
    omega
  · convert packetAt_product pa za using 1
    rw [pow_succ]
    ring

set_option exponentiation.threshold 4000 in
theorem base_rep {q d H w e : ℕ} (oq : Odd q) (dp : 1 ≤ d)
    (small : d ≤ 3900) (hp : 1 ≤ H) (wp : 377 ≤ w) : Rep q d H w e := by
  have eq : q % 2^d ≡ q [MOD 2^d] := Nat.mod_modEq _ _
  have odd : Odd (q % 2^d) := by
    rw [Nat.odd_iff]
    exact Eq.trans (eq.of_dvd (dvd_pow_self 2 (by omega))) (Nat.odd_iff.mp oq)
  have lim := Nat.mod_lt q (by positivity : 0 < 2^d)
  refine ⟨_,odd,eq,lim.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ hp)),Greedy.packetAt_pow_mul e (packetAt_widen wp ?_)⟩
  exact greedyBase odd.pos (lim.trans_le (Nat.pow_le_pow_right (by decide) small))

def RepsAt (w : ℕ) : Prop :=
  ∀ q R : ℕ, Odd q → 1 ≤ R → R ≤ cap → Rep q R 5 w (R/25)

def ShortAt (w : ℕ) : Prop :=
  ∀ q R : ℕ, Odd q → 1 ≤ R → R ≤ cap → Rep q R 9 w 3

theorem first_pass {w : ℕ} (roomW : 377 ≤ w) (rule : FactorRule) (res : RepsAt w) (e q d : ℕ) (oq : Odd q)
    (dp : 1 ≤ d) (dc : d ≤ cap) (lim : d ≤ 2^e) : Rep q d 7 (w+2) e := by
  induction e generalizing d with
  | zero => exact base_rep oq dp (by norm_num at lim; omega) (by decide) (by omega)
  | succ e ih =>
    by_cases sm : d ≤ 3900
    · exact base_rep oq dp sm (by decide) (by omega)
    let a := (d+1)/2
    rw [pow_succ] at lim
    apply extend (H := 5) (w := w) (a := a) rule oq (by unfold a; omega)
      (by unfold a; omega) (by unfold a; omega) (by decide) (by omega)
      (ih a (by unfold a; omega) (by unfold a; omega) (by unfold a; omega))
    intro u R ou rp le
    exact (res u R ou rp (by omega)).raise (by omega) (by unfold a at *; omega)

def endpoint : ℕ → ℕ
  | 0 => 3900
  | e+1 => endpoint e + 2^(endpoint e-1)

theorem second_pass {w : ℕ} (roomW : 377 ≤ w) (rule : FactorRule) (res : RepsAt w) (e q d : ℕ) (oq : Odd q)
    (dp : 1 ≤ d) (dc : d ≤ cap) (lim : d ≤ endpoint e) : Rep q d 9 (w+4) e := by
  induction e generalizing d with
  | zero => exact base_rep oq dp lim (by decide) (by omega)
  | succ e ih =>
    by_cases sm : d ≤ 3900
    · exact base_rep oq dp sm (by decide) (by omega)
    have pos : 3900 ≤ endpoint e := by
      clear lim ih
      induction e with
      | zero => exact le_rfl
      | succ e h => rw [endpoint]; exact h.trans (Nat.le_add_right _ _)
    let a := min (endpoint e) ((d+1)/2)
    have room : d-a ≤ 2^(a-1) := by
      rw [endpoint] at lim
      unfold a
      rcases le_total (endpoint e) ((d+1)/2) with h|h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]
        have := Nat.lt_two_pow_self (n := (d+1)/2-1)
        omega
    apply extend (H := 7) (w := (w+2)) (a := a) rule oq (by unfold a; omega)
      (by unfold a; omega) (by unfold a; omega) (by decide) (by omega)
      (ih a (by unfold a; omega) (by unfold a; omega) (min_le_left _ _))
    intro u R ou rp le
    exact first_pass roomW rule res _ u R ou rp (by omega) (le.trans room)

theorem advance {m e : ℕ} (h : m+1 ≤ endpoint e) :
    2^m + 1 ≤ endpoint (e+1) := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ endpoint e-1 by omega)
  rw [endpoint]
  exact (Nat.add_le_add le (show 1 ≤ endpoint e by omega)).trans_eq (add_comm _ _)

theorem endpoint_cap : cap ≤ endpoint 3 := by
  have a := advance (m := 16) (e := 0) (by decide)
  have b : topIndex+1 ≤ endpoint 1 :=
    le_trans (by rw [topIndex_eq]; decide : topIndex+1 ≤ 2^16+1) a
  exact Nat.le_of_succ_le (advance (advance b))

theorem shortAt {w : ℕ} (roomW : 377 ≤ w) (res : RepsAt w) : ShortAt (w+4) :=
  fun q R oq rp rc => second_pass roomW factor res 3 q R oq rp rc (rc.trans endpoint_cap)

theorem short (res : Residues) : Short := shortAt (w := 2071) (by decide) res

end Young.Explicit.Balanced
