import Young.AppendixA

/-! Young 2612.08633, Lemma A.1: iterating (A.1) along tower scales gives
packets of every odd length q ≤ x at log-width O(11^(log* x)). -/

namespace Young.AppendixA
open ButsonTowers.ShortIntervalLengths ButsonTowers.ShortIntervalBound

variable {P : ℕ → ℕ → Prop}

theorem friable_room {κ c T : ℕ} (hκ : κ ≤ c) (hc : 64 ≤ c) (hT : 2 ≤ T) :
    2^64 * (8*(2^(2*c+3)*2^T))^κ ≤ 2^(2^(2*c+3)*T) := by
  have e : 8*(2^(2*c+3)*2^T) = 2^(3+(2*c+3)+T) := by
    rw [pow_add, pow_add]; norm_num; ring
  rw [e, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have cc : c*c < 2^(2*c) := by
    have h := Nat.lt_two_pow_self (n := c)
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' h h
  have K : 8*(c*c) ≤ 2^(2*c+3) := by
    rw [pow_add]; norm_num; omega
  have h1 : κ*(3+(2*c+3)+T) ≤ c*(3+(2*c+3)+T) := Nat.mul_le_mul_right _ hκ
  have h2 : 8*(c*c)*T ≤ 2^(2*c+3)*T := Nat.mul_le_mul_right _ K
  have a1 : c*T ≤ 4*(c*c)*T := Nat.mul_le_mul_right T (by nlinarith)
  have a2 : 8*(c*c) ≤ 4*(c*c)*T := by nlinarith
  have a3 : 6*c + 2*(c*c) + 64 ≤ 8*(c*c) := by nlinarith
  calc 64 + (3+(2*c+3)+T)*κ ≤ 64 + c*(3+(2*c+3)+T) := by
        rw [mul_comm]; exact Nat.add_le_add_left h1 64
    _ = (6*c + 2*(c*c) + 64) + c*T := by ring
    _ ≤ 8*(c*c)*T := by nlinarith
    _ ≤ 2^(2*c+3)*T := h2

/-- Lemma A.1 with the iterated logarithm of the cutoff. -/
theorem uniform_widths {κ n₀ : ℕ} (hκ : 1 ≤ κ) (five : FiveLogSmooth κ n₀)
    (r : Rules P) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∀ q ≤ ⌊x⌋₊+1, Odd q →
      ∃ e ≤ C*11^logStar x, P e q := by
  let c := κ+n₀+64
  let K := 2^(2*c+3)
  have Kbig : 2 ≤ K := by
    have := Nat.one_le_two_pow (n := 2*c+2)
    dsimp [K]; rw [pow_succ]; omega
  have cK : c ≤ K := (Nat.lt_two_pow_self (n := c)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨base,hbase,small⟩ := uniform_base r (K*tower 0)
  let F : ℕ → ℕ := Nat.rec base (fun _ f => 11*f+12)
  have levels (i : ℕ) : 1 ≤ F i ∧ ExactThrough P (F i) (K*tower i) := by
    induction i with
    | zero => exact ⟨hbase, small⟩
    | succ i ih =>
      have T2 : 2 ≤ tower i := by have := level_le i; omega
      have hB : 64 ≤ K*tower i := by
        have : 64 ≤ K := by omega
        nlinarith
      have room := next_scale_room K i Kbig
      have hy : 2 ≤ (8*(K*tower (i+1)))^κ := by
        have : 2 ≤ 8*(K*tower (i+1)) := by
          have := level_le (i+1); nlinarith
        calc 2 ≤ 8*(K*tower (i+1)) := this
          _ = (8*(K*tower (i+1)))^1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) hκ
      have fri : 2^64*(8*(K*tower (i+1)))^κ ≤ 2^(K*tower i) :=
        friable_room (by omega) (by omega) T2
      have start : n₀ ≤ 2^(K*tower i) := by
        have h1 : n₀ ≤ K := by omega
        have h2 : K < 2^K := Nat.lt_two_pow_self
        have h3 : 2^K ≤ 2^(K*tower i) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        omega
      exact ⟨by change 1 ≤ 11*F i+12; omega,
        step_of_log five r ih.1 hB room hy fri start ih.2⟩
  have growth (i : ℕ) : F i + 2 ≤ (base+2)*11^i := by
    induction i with
    | zero => simp [F]
    | succ i ih =>
      change 11*F i+12+2 ≤ (base+2)*11^(i+1)
      rw [pow_succ]; nlinarith
  refine ⟨base+2, fun x _ q bound odd => ?_⟩
  let i := logStar x
  have le : ⌊x⌋₊ ≤ tower i := Nat.floor_le_of_le (le_tower_logStar x)
  have two : 2 ≤ tower i := by have := level_le i; omega
  have gap : tower i + 1 < 2^(K*tower i) := by
    have h := Nat.lt_two_pow_self (n := tower i)
    have h' : 2^(tower i) ≤ 2^(K*tower i) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h'' : tower i + 1 < 2^(tower i) := by
      have g (z : ℕ) (hz : 2 ≤ z) : z+1 < 2^z := by
        induction z with
        | zero => omega
        | succ z ih =>
          by_cases h : z < 2
          · have : z = 1 := by omega
            subst this; norm_num
          · have := ih (by omega); rw [pow_succ]; omega
      exact g _ two
    omega
  have pos : 0 < q := by obtain ⟨j,h⟩ := odd; omega
  exact ⟨F i, (Nat.le_add_right _ 2).trans (growth i), (levels i).2 q pos (by omega)⟩

/-- Lemma A.1 for actual packets. -/
theorem packet_uniform_widths {κ n₀ : ℕ} (hκ : 1 ≤ κ) (five : FiveLogSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∀ q ≤ ⌊x⌋₊+1, Odd q →
      ∃ e ≤ C*11^logStar x, PacketAt e q :=
  uniform_widths hκ five ⟨packetAt_unit, packetAt_widen, packetAt_product, packetAt_insert⟩

end Young.AppendixA
