import Young.BalancedBase

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young.Explicit.Balanced

def Stage (w B D : ℕ) : Prop := ∀ n : ℕ, 0 < n → n < 2^B →
  ∃ e : ℕ, 1000*e ≤ D*(n.log2+1) ∧ PacketAt w (2^e*n)

def BalancedProducts : Prop :=
  ∀ n : ℕ, 0 < n → 3900 < n.log2+1 → n.log2+1 ≤ cap →
    ∃ (k : ℕ) (t : ℝ) (L : List (List ℕ)), 1 ≤ k ∧ 1900 < t ∧
      t < (k+2)*(64*Real.logb 2 t+1) ∧ 2*t < ((n.log2+1:ℕ):ℝ) ∧
      690*(2*k+2) ≤ n.log2+1 ∧ L.length = 3 ∧ (L.map List.prod).sum = n ∧
      ∀ l ∈ L, l.length = 2*k+2 ∧ l.prod ≤ n ∧ ∀ a ∈ l, 0 < a ∧
        ((a.log2+1:ℕ):ℝ) ≤ t/(k+1)+2

theorem product {w B D : ℕ} (stage : Stage w B D) (L : List ℕ)
    (hne : L ≠ []) (ok : ∀ a ∈ L, 0 < a ∧ a < 2^B) :
    0 < L.prod ∧ ∃ e : ℕ, 1000*(e+1) ≤ D*(L.prod.log2+L.length)+1000*L.length ∧
      PacketAt w (2^e*L.prod) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨ap,al⟩ := ok a (by simp)
    obtain ⟨i,hi,pa⟩ := stage a ap al
    by_cases nil : L = []
    · subst L
      simp only [List.prod_cons,List.prod_nil,mul_one,List.length_cons,List.length_nil,zero_add]
      exact ⟨ap,i,by omega,pa⟩
    obtain ⟨lp,k,hk,pl⟩ := ih nil (fun b hb => ok b (by simp [hb]))
    rw [List.prod_cons,List.length_cons]
    refine ⟨Nat.mul_pos ap lp,i+k+1,?_,?_⟩
    · have log : a.log2 + L.prod.log2 ≤ (a*L.prod).log2 := by
        apply (Nat.le_log2 (Nat.mul_pos ap lp).ne').mpr
        rw [pow_add]
        exact Nat.mul_le_mul ((Nat.le_log2 ap.ne').mp le_rfl) ((Nat.le_log2 lp.ne').mp le_rfl)
      have := Nat.mul_le_mul_left D log
      simp only [Nat.mul_add,Nat.mul_one] at hi hk this ⊢
      omega
    · convert packetAt_product pa pl using 1
      rw [pow_succ,pow_add]
      ring

set_option exponentiation.threshold 4000 in
theorem step {w B b D : ℕ} (wp : 229 ≤ w) (dp : D ≤ 6)
    (bc : B ≤ cap) (input : BalancedProducts)
    (size : ∀ (t : ℝ) (k : ℕ), 1 ≤ k → 1900 < t → t ≤ B →
      t < (k+2)*(64*Real.logb 2 t+1) → t/(k+1)+2 ≤ b)
    (prev : Stage w b D) : Stage (3*w+2) B (D+3) := by
  intro n hn lim
  have nl : n.log2+1 ≤ B := (Nat.log2_lt hn.ne').mpr lim
  by_cases sm : n.log2+1 ≤ 3900
  · refine ⟨0,by simp,?_⟩
    rw [pow_zero,one_mul]
    exact packetAt_widen (by omega) (greedyBase hn ((Nat.log2_lt hn.ne').mp sm))
  obtain ⟨k,t,L,kp,tp,ht,tn,few,len,total,ok⟩ := input n hn (by omega) (nl.trans bc)
  have tb : t ≤ B := by
    have le : ((n.log2+1:ℕ):ℝ) ≤ B := by exact_mod_cast nl
    linarith
  have bits := size t k kp tp tb ht
  let E := ((D+3)*(n.log2+1))/1000
  have term (a : ℕ) (ha : a ∈ L.map List.prod) :
      1 ≤ E ∧ PacketAt w (2^(E-1)*a) := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    obtain ⟨card,le,good⟩ := ok l hl
    have valid : ∀ x ∈ l, 0 < x ∧ x < 2^b := by
      intro x hx
      obtain ⟨xp,sz⟩ := good x hx
      exact ⟨xp,(Nat.log2_lt xp.ne').mp (by exact_mod_cast sz.trans bits)⟩
    obtain ⟨lp,e,he,pa⟩ := product prev l (List.length_pos_iff.mp (by omega)) valid
    have lg : l.prod.log2 ≤ n.log2 := (Nat.le_log2 hn.ne').mpr
      (((Nat.le_log2 lp.ne').mp le_rfl).trans le)
    rw [card] at he
    have bound : e+1 ≤ E := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
      have h1 := Nat.mul_le_mul_left D lg
      have h2 := Nat.mul_le_mul_right (2*k+2) dp
      rw [Nat.mul_add D] at he
      rw [Nat.add_mul D,Nat.mul_add D]
      omega
    exact ⟨by omega,raise_excess ⟨packetAt_unit,packetAt_widen,packetAt_product,packetAt_insert⟩
      (by omega) (by omega) pa⟩
  have sz : (L.map List.prod).length = 3 := by simp [len]
  have ne : L.map List.prod ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
  have ep := (term a ha).1
  have p := packetSum (by omega : 1 ≤ w) _ ne (fun a h => (term a h).2)
  rw [sz,total,Nat.sub_add_cancel ep] at p
  exact ⟨E,by unfold E; omega,packetAt_widen (by omega) p⟩

theorem stage_next {w b D m : ℕ} (wp : 229 ≤ w) (dp : D ≤ 6)
    (bc : 2^m ≤ cap) (input : BalancedProducts)
    (bb : 1391 ≤ b) (room : 65*m ≤ b) (prev : Stage w b D) :
    Stage (3*w+2) (2^m) (D+3) := by
  apply step wp dp bc input _ prev
  intro t k kp tp tb ht
  rcases le_or_gt t (2^21) with h|h
  · exact (factor_bits tp h kp ht).trans (by exact_mod_cast bb)
  have log := logb_le_of_le_two_pow (by linarith : 0 < t) (m := m) (by exact_mod_cast tb)
  apply (factor_bits_large h ht).trans
  exact (mul_le_mul_of_nonneg_left log (by norm_num : (0:ℝ) ≤ 65)).trans (by exact_mod_cast room)

set_option exponentiation.threshold 4000 in
theorem stage_one (input : BalancedProducts) (bc : 2^21 ≤ cap) : Stage 689 (2^21) 3 := by
  have base : Stage 229 1391 0 := by
    intro n hn h
    exact ⟨0,by simp,by simpa only [pow_zero,one_mul] using small hn h⟩
  apply step (by decide : 229 ≤ 229) (by decide : 0 ≤ 6) bc input _ base
  intro t k kp tp tb ht
  exact factor_bits tp (by exact_mod_cast tb) kp ht

theorem stage_two (input : BalancedProducts) {m : ℕ} (hm : m = 32000) :
    Stage 2069 (2^m) 6 := by
  have le : topIndex + 7 ≤ m := by rw [topIndex_eq,hm]; decide
  have b : m ≤ 2^topIndex := by
    have sm : 15 ≤ topIndex := by rw [topIndex_eq]; decide
    exact (show m ≤ 2^15 by rw [hm]; decide).trans (Nat.pow_le_pow_right (by decide) sm)
  have bc : 2^m ≤ cap := Nat.pow_le_pow_right (by decide) b
  have lo : 21 ≤ m := by omega
  have first := stage_one input ((Nat.pow_le_pow_right (by decide) lo).trans bc)
  exact stage_next (by decide) (by decide) bc input (by decide)
    (by rw [hm]; decide) first

theorem stages (input : BalancedProducts) : Weak := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m = 32000 := ⟨_,rfl⟩
  have le : topIndex + 7 ≤ m := by rw [topIndex_eq,hm]; decide
  have lo : 21 ≤ m := by omega
  have second := stage_two input hm
  have room : 65*2^topIndex ≤ 2^m := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  exact stage_next (by decide) (by decide) (le_refl cap) input
    (le_trans (by decide : 1391 ≤ 2^21) (Nat.pow_le_pow_right (by decide) lo)) room second

end Young.Explicit.Balanced
